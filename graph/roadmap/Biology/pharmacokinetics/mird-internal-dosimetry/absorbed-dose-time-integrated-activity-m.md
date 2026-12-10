# MIRD absorbed dose and time-integrated activity under mono-exponential clearance

Let the source regions `σ` be finite, let `A rS t` be the activity in source region `rS` at time
`t` after administration, `Δ` the mean energy emitted per decay, `φ rT rS ∈ [0, 1]` the absorbed
fractions and `M rT` the target masses; write $D$ for the mean absorbed dose (`absorbedDose`),
$\tilde A$ for the time-integrated activity (`timeIntegratedActivity`) and
$T = \log 2 / \lambda$ for the half-life at rate $\lambda$ (`halfLife`). Then:

1. for every target region $r_T$,
    $D(r_T) = \sum_S \tilde A(r_S)\,\Delta\,\phi(r_T \leftarrow r_S) / M(r_T)$: the
    contributions of the source regions add, each being its time-integrated activity times the
    mean energy $\Delta\,\phi(r_T \leftarrow r_S)$ absorbed in $r_T$ per decay in $r_S$, divided
    by the target mass (with `x / 0 = 0` when $M(r_T) = 0$);
2. for every source region $r_S$, all real $f_S$ and $A_0$ (in the model $0 \le f_S \le 1$ is
    the fraction of the administered activity $A_0$ taken up by $r_S$) and all rates
    $\lambda_B > 0$ (biological clearance) and $\lambda_P > 0$ (physical decay), if
    $A(r_S, t) = f_S A_0 e^{-\lambda_e t}$ for all $t > 0$, where
    $\lambda_e = \lambda_B + \lambda_P$, then, with the half-lives $T_B$, $T_P$ and $T_e$ of
    $\lambda_B$, $\lambda_P$ and $\lambda_e$:
    * $A(r_S, \cdot)$ is integrable on `(0, ∞)`, and $\int_0^T A(r_S, t)\,dt$ tends to
      $f_S A_0 / \lambda_e$ as $T \to \infty$;
    * $\tilde A(r_S) = f_S A_0 / \lambda_e = f_S A_0 T_e / \log 2$;
    * $1 / T_e = 1 / T_B + 1 / T_P$, and $T_e < T_B$ and $T_e < T_P$.

## Sources

- G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in cancer: clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1 (Eqs. 2 and 3, and the activity curve $A(r_S, t) = A_0 f_S e^{-\lambda_e t}$ and the S value in its figure, which writes $M(r_S)$ for the mass of the target) and Box 2 (the sum over source elements). The integrability, the closed form $f_S A_0 / \lambda_e$ and the half-life relations are not in the source: they follow from $\int_0^\infty e^{-\lambda t}\,dt = 1 / \lambda$ and $T = \log 2 / \lambda$.
