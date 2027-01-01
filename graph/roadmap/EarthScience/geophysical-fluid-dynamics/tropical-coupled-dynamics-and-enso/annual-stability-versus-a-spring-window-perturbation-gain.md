# Annual stability versus a spring-window perturbation gain

Use the [linear perturbation equation about zero anomalies](annual-return-matrix-of-the-zero-anomaly-recharge-oscillator.md)
of the seasonal ENSO recharge oscillator with both noise inputs identically zero. Write $U(t,s)$
for its evolution from $s$ to $t$ in years, $M_s=U(s+1,s)$ for the annual return matrix and
$\lambda_1,\lambda_2$ for its complex Floquet multipliers, counted with algebraic multiplicity.
Fix units for temperature and depth throughout, and use the Euclidean norm of the numerical
coordinates $(\delta T,\delta h)$ and its induced matrix norm.

The following tests concern the linear equation, not the nonlinear or stochastically forced system.

- It is uniformly exponentially stable, meaning that $\|U(t,s)\|_2\le K e^{-\gamma(t-s)}$ for
  some $K,\gamma>0$ and all $t\ge s$, if and only if both multipliers have modulus strictly
  less than one. This is also equivalent to every solution tending to zero as $t\to\infty$.
- The evolution is uniformly bounded for all $t\ge s$ if and only if both multipliers have
  modulus at most one and every multiplier of modulus one is semisimple: its eigenspace over
  $\mathbb C$ has dimension equal to its algebraic multiplicity.

Fix the calendar phase of the seasonal coefficient. For a March 1 start $s$ and a lead of one
quarter of a year, put $W=U(s+1/4,s)$. The maximum anomaly amplification over the full
perturbation plane is

$$
G_s=\max_{\|z\|_2=1}\|Wz\|_2=\sigma_{\max}(W)
    =\sqrt{\lambda_{\max}(W^{\mathsf T}W)},
$$

where $\sigma_{\max}$ is the largest singular value and $\lambda_{\max}$ the largest eigenvalue
of a real symmetric matrix. Annual multipliers alone do not determine a quarter-year gain for
general periodic linear equations. The gain is a deterministic norm, not a measure of forecast
skill.

## Depends on

- [Annual return matrix of the zero-anomaly recharge oscillator](annual-return-matrix-of-the-zero-anomaly-recharge-oscillator.md)
- [Monodromy matrix and Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)
- [The operator norm as the infimum of uniform bounds](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)
- [Singular values of a linear map](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Shift invariance of the principal matrix solution](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Real and complex stability of a real linear system agree](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/real-and-complex-stability-of-a-real-linear-system-agree.md)
- [Exponential stability of linear difference equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md)
- [The spectrum of a real two-dimensional matrix through complex eigenvectors](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-exists-mul-vec-eq-smul.md)
- [Cayley–Hamilton identity for two-dimensional matrices](../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [The spectral norm is the largest singular value](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Expansion

The calculation leaves open whether boreal spring brings a loss of forecast skill. One test would
compare the correlation across years between predicted and observed Niño-3 temperature anomalies
for March 1 starts and other start months at the same quarter-year lead. That comparison requires
paired forecasts and observations with nonzero variances, a common anomaly baseline, and a
specified treatment of initialization errors and forcing. It remains separate from the gain
calculation and from the persistence of temperature anomalies.

## Related topics

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
  gives sufficient conditions for boundedness and asymptotic stability.
- [Three-month optimal growth on the unstable and neutral ENSO modes](three-month-optimal-growth.md)
  restricts perturbations to two modes along a cycle under July conditions. Its growth phase
  is not a calendar start month in the seasonal recharge model.

## Sources

The stability tests and gain comparison are derived here. The following references give
background on the observational question and the different perturbation settings.

- J. Vialard et al., [*The El Niño Southern Oscillation (ENSO) Recharge Oscillator Conceptual Model: Achievements and Future Prospects*](https://archimer.ifremer.fr/doc/00933/104441/118460.pdf),
  *Reviews of Geophysics* 63 (2025), e2024RG000843, published version, §4.2, p. 20 (not read; unverified),
  and Fig. 10, p. 18 (not read; unverified), for persistence by starting month.
- R. M. Samelson and E. Tziperman, [*Instability of the Chaotic ENSO: The Growth-Phase Predictability Barrier*](https://groups.seas.harvard.edu/climate/eli/reprints/Samelson-Tziperman-2001.pdf),
  *Journal of the Atmospheric Sciences* 58 (1 December 2001), §2a, pp. 3614–3615 (not read; unverified),
  §3b, p. 3622 (not read; unverified), and §4, p. 3624 (not read; unverified), on growth phase
  versus season.
