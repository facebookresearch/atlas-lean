# Sparse models for optimal instruments and Lasso estimation

This page defines the predicate of sparse models for optimal instruments and Lasso estimation on triangular-array data over a probability space $(\Omega,\mathcal F,\mu)$. The predicate is exactly the conjunction of the following defining conditions. Sample size $n$ is positive; Lean represents it by index $n-1$. The dimensions $k_d$, $k_e$ and $k_x$ are fixed natural numbers with $k_e \le k_d$, while $p=p_n$ and $s=s_n$ are natural-valued sequences. Zero dimensions and sparsity budgets exceeding $p$ are allowed. Conditions indexed by $l$ are quantified over $l=1,\dots,k_e$, and the maxima below mean componentwise bounds for every such $l$.

The instruments $x_i$, the functions $D$, $f$ and $a_l$, and the error bounds $c_s$ are measurable; the coordinates of $d_i$, the errors $\epsilon_i$ and the residuals $v_{il}$ are integrable. The probability events defining RE and SE are measurable. Model equations and conditional-expectation identities hold almost surely. The Lasso argmin, selected-set containment, post-Lasso support and post-Lasso argmin conditions also hold almost surely. The defining formulas for the recorded derived quantities hold pointwise.

_IV model._ $y_i = d_i'\alpha_0 + \epsilon_i$ with $E[\epsilon_i \mid x_i] = 0$, where $d_i$ is a $k_d$-vector whose first $k_e$ entries are endogenous and $x_i$ is a vector of instruments. For a $k_d$-vector of instruments $A(x_i)$, the IV estimator is $\hat\alpha = (E_n[A(x_i)d_i'])^{-1}E_n[A(x_i)y_i]$, where $E_n$ is the sample average. The inverse is Mathlib's total matrix inverse; the usual IV-estimator interpretation applies on nonsingular moment matrices. The _optimal instrument_ is $D(x_i) = E[d_i \mid x_i]$, with components $D_l(x_i) = E[d_{il} \mid x_i]$.

_First stage._ $d_{il} = D_l(x_i) + v_{il}$ with $E[v_{il} \mid x_i] = 0$, for $l = 1, \dots, k_e$. The $p$ technical instruments are $f_i = (f_1(x_i), \dots, f_p(x_i))'$, with $p$ possibly much larger than $n$.

_Condition AS (approximate sparsity)._ $D_l(x_i) = f_i'\beta_{l0} + a_l(x_i)$, $l = 1, \dots, k_e$, with $k_e$ fixed, $\max_l \|\beta_{l0}\|_0 \le s = o(n)$ and $\max_l (E_n a_l(x_i)^2)^{1/2} \le c_s \lesssim_P \sqrt{s/n}$. Here $c_s \ge 0$ almost surely, and $c_s \lesssim_P r_n$ means that for every $\eta>0$ there is a constant $B>0$ such that, eventually in $n$, $\mu\{\omega: B r_n < |c_s(\omega)|\}\le\eta$.

_Lasso and post-Lasso._ With $\hat Q_l(\beta) = E_n[(d_{il} - f_i'\beta)^2]$, the _Lasso_ estimator satisfies, almost surely,

$$
\hat\beta_{lL} \in \arg\min_{\beta \in \mathbb R^p} \hat Q_l(\beta) + \frac{\lambda}{n}\|\hat\Upsilon_l\beta\|_1,
$$

with penalty level $\lambda$ and diagonal penalty loadings $\hat\Upsilon_l$, whose ideal values are $\hat\gamma^0_{lj} = (E_n[f_{ij}^2v_{il}^2])^{1/2}$. The _post-Lasso_ estimator minimizes $\hat Q_l(\beta)$ over $\beta$ supported in a set $\hat I_l$ containing the Lasso support $\hat T_l = \{j : \hat\beta_{lLj} \ne 0\}$; its support, this containment, and its minimization condition hold almost surely. The estimated optimal instrument is $\hat D_l(x_i) = f_i'\hat\beta_l$, for either the Lasso or post-Lasso coefficient estimate.

_Moduli of the Gram matrix._ For $M = E_n[f_if_i']$, $C > 0$ and $T \subseteq \{1, \dots, p\}$, let

$$
\Delta_{C,T} = \{\delta \ne 0 : \|\delta_{T^c}\|_1 \le C\|\delta_T\|_1\}.
$$

The _restricted eigenvalue_ is defined through

$$
\kappa_C^2(M) = \inf\{s\, \delta'M\delta / \|\delta_T\|_1^2 : \delta \in \Delta_{C,T},\ |T| \le s\}.
$$

With $\Delta(m) = \{\delta : \|\delta\|_0 \le m,\ \|\delta\|_2 = 1\}$ for natural $m$, the _sparse eigenvalues_ are $\phi_{\min}(m)(M) = \inf_{\Delta(m)}\delta'M\delta$ and $\phi_{\max}(m)(M) = \sup_{\Delta(m)}\delta'M\delta$. These sparse extrema agree with minimum and maximum when $\Delta(m)$ is nonempty. Empty sets and arguments outside the usual domains use Mathlib's totalized `sInf`/`sSup` convention.

_Condition RE_ means that for every $C>0$ there is a constant $k>0$ such that $\mu\{k\le\kappa_C(E_n[f_if_i'])\}\to1$. _Condition SE_ means that for every $C>0$ there are constants $0<\mathrm{lo}\le\mathrm{hi}$ such that
$\mu\{\mathrm{lo}\le\phi_{\min}(\lceil Cs\rceil)(E_n[f_if_i']),\ \phi_{\max}(\lceil Cs\rceil)(E_n[f_if_i'])\le\mathrm{hi}\}\to1$.
Nonintegral $Cs$ is rounded up. RE and SE are recorded predicates on the model; their truth is not required for membership in the model class.

## Expansion

Proof prerequisites:

None: this page defines objects.

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Sections 2.1–2.3 (the IV model, Condition AS, equations (2.3), (2.4) and (2.8)) and Section 3.1 (restricted and sparse eigenvalues, Conditions RE and SE).
