# Surface-erosion release from a slab, cylinder or sphere

Under the constant-rate surface-erosion model, the cumulative fraction of drug released from a uniformly loaded slab ($n = 1$), infinite cylinder ($n = 2$), or sphere ($n = 3$) equals $1 - (1 - t/t_f)^n$ for $0 \le t \le t_f = a/v$ (equivalently $1 - (1 - k_0 t/(C_0 a))^n$ in Hopfenberg's parameterization $v = k_0/C_0$) and $1$ for $t \ge t_f$.

**Setting.** Work in the [surface-erosion drug release model](surface-erosion-drug-release-model.md) with characteristic dimension $a > 0$, uniform initial concentration $C_0 > 0$, constant normal recession speed $v > 0$, exhaustion time $t_f = a/v$, geometry exponent $n \in \{1, 2, 3\}$, and remaining dimension $r(t) = \max(a - v t, 0)$.

**Theorem.**

1. *Surface-erosion release law.* For every $n \in \{1, 2, 3\}$,

    $$
    \frac{M_t}{M_\infty} = 1 - \left(1 - \frac{t}{t_f}\right)^n \qquad (0 \le t \le t_f),
    $$

    and $M_t / M_\infty = 1$ for every $t \ge t_f$. In Hopfenberg's parameterization with zero-order surface erosion constant $k_0 = C_0 v > 0$ (so $t_f = C_0 a / k_0$), this reads

    $$
    \frac{M_t}{M_\infty} = 1 - \left(1 - \frac{k_0 t}{C_0 a}\right)^n \qquad \left(0 \le t \le \frac{C_0 a}{k_0}\right).
    $$

2. *Zero-order planar case.* For a planar sheet ($n = 1$), the released fraction grows linearly with time on $[0, t_f]$:

    $$
    \frac{M_t}{M_\infty} = \frac{t}{t_f} \qquad (0 \le t \le t_f).
    $$

## Depends on

- [Surface-erosion drug release model](surface-erosion-drug-release-model.md)

## Proof depends on

- [Surface-erosion drug release model](surface-erosion-drug-release-model.md)

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): sections "3.3.1. Kinetics of Release from a Sheet of Thickness 2l" (Eqs. (42)–(44)), "3.3.2. Kinetics of Release from a Sphere of Initial Radius r0" (Eqs. (45)–(46)), and "3.3.4. Empirical Surface Erosion Models" (Eq. (48), Hopfenberg model for $n = 1, 2, 3$).
- S. Dash, P. N. Murthy, L. Nath and P. Chowdhury, "Kinetic modeling on drug release from controlled drug delivery systems", *Acta Poloniae Pharmaceutica – Drug Research* 67(3) (2010), 217–223, <https://ptfarm.pl/pub/File/Acta_Poloniae/2010/3/217.pdf>: section "Hopfenberg model" (p. 221), Eq. (17) ($M_t / M_\infty = 1 - [1 - k_0 t / (C_L a)]^n$ for $n = 1, 2, 3$).
- J. Li and D. J. Mooney, "Designing hydrogels for controlled drug delivery", *Nature Reviews Materials* 1 (2016), 16071, <https://doi.org/10.1038/natrevmats.2016.71> (PMC5898614): section "Controlled release through network degradation" (surface erosion produces fairly linear mass loss and near zero-order release).
