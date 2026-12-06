# Direct Work

Fixed person-year design: follow-up times, three background covariates, two effect
modifiers, and the known second exposure. -/
structure ERRDesign (n : ℕ) where
  time : Fin n → ℝ
  background : Fin 3 → Fin n → ℝ
  modifier : Fin 2 → Fin n → ℝ
  knownDose : Fin n → ℝ

/-- Background hazard $e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ of person-year $i$, with
the parameter order $\theta = (a_0, a_1, a_2, a_3, b_1, a_4, a_5, b_2)$. -/
noncomputable def backgroundRate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 0 + θ 1 * d.background 0 i + θ 2 * d.background 1 i +
    θ 3 * d.background 2 i)

/-- Multiplicative effect modifier $e^{a_4 A_{1,i} + a_5 A_{2,i}}$ of the uncertain first dose
for person-year $i$. -/
noncomputable def effectModifier {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i)

/-- Excess relative risk hazard of person-year $i$ at the first-exposure vector $x$:
the background rate $r_i$ (`backgroundRate`) times $1 + b_1 x_i m_i + b_2 X_{2,i}$, where
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$ is the effect modifier and $X_{2,i}$ the known dose. It is
a hazard only where the bracket is nonnegative. -/
noncomputable def hazard {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  backgroundRate d θ i * (1 + θ 4 * x i * effectModifier d θ i + θ 7 * d.knownDose i)

/-- The Poisson mean $t_i h_i$ of person-year $i$: its follow-up time times its hazard. -/
noncomputable def countMean {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => d.time i * hazard d θ x i

/-- Independent Poisson event counts with means $t_i h_i$, conditional on a fixed dose vector;
a negative mean is read as $0$. -/
noncomputable def countLaw {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i => poissonMeasure (Real.toNNReal (countMean d θ x i))

/-- Product Poisson likelihood $\prod_i e^{-\mu_i} \mu_i^{y_i} / y_i!$ of the counts $y$, with means
$\mu_i = t_i h_i$. -/
noncomputable def likelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, poissonLik (fun _ => countMean d θ x i) (y i) 0

/-- Piecewise-exponential survival likelihood, omitting factors independent of the
parameters (event counts are held fixed). -/
noncomputable def survivalLikelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, hazard d θ x i ^ y i * Real.exp (-countMean d θ x i)

/-- The SUMA dose-error relations under the law $P$ of the dose errors, given the Monte Carlo
mean vector $z$: the shared errors $\epsilon_{SM}, \epsilon_{SA}$ and the unshared errors
$\epsilon_{M,i}, \epsilon_{A,i}$ are integrable, with $E\epsilon_{SM} = E\epsilon_{M,i} = 1$ and
$E\epsilon_{SA} = E\epsilon_{A,i} = 0$; almost surely
$x_i = \epsilon_{SM}\,\epsilon_{M,i}\,z_i + \epsilon_{SA} + \epsilon_{A,i}$; and $E x_i = z_i$ (the
Berkson condition). -/
def IsSUMA {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (z : Fin n → ℝ) (sm sa : Ω → ℝ)
    (um ua : Fin n → Ω → ℝ) : Prop :=
  Integrable sm P ∧ Integrable sa P ∧
  (∀ i, Integrable (um i) P ∧ Integrable (ua i) P) ∧
  (∫ ω, sm ω ∂P) = 1 ∧ (∫ ω, sa ω ∂P) = 0 ∧
  (∀ i, (∫ ω, um i ω ∂P) = 1 ∧ (∫ ω, ua i ω ∂P) = 0) ∧
  (∀ᵐ ω ∂P, ∀ i, x ω i = sm ω * um i ω * z i + sa ω + ua i ω) ∧
  (∀ i, (∫ ω, x ω i ∂P) = z i)

/-- The law of the event counts averaged over the dose errors: the mixture under $P$ of the
independent Poisson laws at the doses $x(\omega)$. -/
noncomputable def mixtureLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (d : ERRDesign n) (θ : Fin 8 → ℝ) (x : Ω → Fin n → ℝ) :
    Measure (Fin n → ℕ) :=
  P.bind fun ω => countLaw d θ (x ω)

/-- Columns of `Q` are derivatives of log-rate at the mean-dose vector. -/
noncomputable def logRateDerivatives {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin n) ℝ :=
  fun j i => deriv (fun (s : ℝ) => Real.log (hazard d (θ + s • Pi.single j 1) z i)) 0

/-- The Poisson score $S(y) = Q\,(y - \mu)$ at the mean-dose fit, with $\mu_i = t_i h_i(z)$, for
real count vectors $y$. -/
noncomputable def score {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  (logRateDerivatives d θ z).mulVec (y - countMean d θ z)

/-- The Fisher information of the Poisson model at the mean doses along the line $\theta + s v$, at
$s = 0$. -/
noncomputable def directionalInformation {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
    (fun (s : ℝ) y => likelihood d (θ + s • v) z y) 0

/-- The Fisher information matrix with entries $I_{jl} = (I(e_j + e_l) - I(e_j - e_l)) / 4$,
where $I(v)$ is the directional Fisher information along $v$. -/
noncomputable def information {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun j l => (directionalInformation d θ z (Pi.single j 1 + Pi.single l 1) -
    directionalInformation d θ z (Pi.single j 1 - Pi.single l 1)) / 4

/-- The diagonal matrix $G = \operatorname{diag}(t_i\, r_i\, m_i)$, with the background rate
$r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ and the effect modifier
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$. The source prints it without the factor $m_i$
(issue #21492). -/
noncomputable def doseSensitivity {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => d.time i * backgroundRate d θ i * effectModifier d θ i

/-- The first-order estimator $\theta + I^{-1} S(y)$. -/
noncomputable def linearizedEstimate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  θ + (information d θ z)⁻¹.mulVec (score d θ z y)

/-- Arithmetic work of dense `p × n` by `n × k` multiplication using a zero-initialized
accumulator: one multiplication and one addition per summand. -/
def productWork (p n k : ℕ) : ℕ :=
  ∑ _r : Fin p, ∑ _c : Fin k, ∑ _i : Fin n, 2

/-- Arithmetic work for covariance of `k` samples with `p` coordinates: sum and divide
for each mean, center each entry, form each centered dot product, then scale each entry.
The reciprocal of `k - 1` is computed once. -/
def covarianceWork (p k : ℕ) : ℕ :=
  2 + (∑ _r : Fin p, k + 1 + k) +
    ∑ _r : Fin p, ∑ _s : Fin p, 2 * k + 1

/-- The work `productWork p n k + covarianceWork p k` of first transforming the replicates by a
$p \times n$ matrix, then taking their covariance. -/
def efficientWork (p n k : ℕ) : ℕ :=
  productWork p n k + covarianceWork p k

/-- The work `covarianceWork n k + 3 p² n²` of taking the $n \times n$ dose covariance, then
evaluating each of the $p^2$ entries of the double contraction as a sum of $n^2$ terms, each
with two multiplications and one addition.
