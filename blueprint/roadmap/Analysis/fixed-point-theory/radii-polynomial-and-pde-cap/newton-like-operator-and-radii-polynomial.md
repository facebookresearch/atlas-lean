# Newton-like fixed-point operator and radii polynomial

Replacing the exact derivative inverse in Newton's method by a fixed bounded injective linear operator $A \approx DF(\bar{x})^{-1}$ turns root-finding for $F(x) = 0$ into a fixed-point problem for $T(x) = x - A F(x)$, whose contraction on $\overline{B_r(\bar{x})}$ is controlled by the radii polynomial $p(r) = Y_0 + (Z_0 - 1)r + Z_2 r^2$.

Let $X$ and $Y$ be Banach spaces, let $U \subseteq X$ be open, let $\bar{x} \in U$ be an approximate zero of a $C^1$ map $F : U \to Y$, and let $A \in \mathcal{B}(Y, X)$ be a fixed bounded **injective** linear operator (acting as an approximate inverse to $DF(\bar{x})$).

1. **Newton-like operator:** The **Newton-like operator** $T : U \to X$ associated with $(F, A)$ is

$$
T(x) := x - A F(x).
$$

Because $A$ is injective, $T(x) = x$ if and only if $F(x) = 0$.

2. **Radii-polynomial bounds and radii polynomial:** Fix $r_* > 0$ with $\overline{B_{r_*}(\bar{x})} \subseteq U$, and let $Y_0, Z_0, Z_2 \ge 0$ be constants satisfying:
   - **Residual bound:** $\|T(\bar{x}) - \bar{x}\|_X = \|A F(\bar{x})\|_X \le Y_0$;
   - **Linearized defect bound:** $\|DT(\bar{x})\|_{\mathcal{B}(X)} = \|I_X - A \, DF(\bar{x})\|_{\mathcal{B}(X)} \le Z_0$;
   - **Derivative-variation (Lipschitz) bound:** $\|DT(x) - DT(\bar{x})\|_{\mathcal{B}(X)} = \|A(DF(x) - DF(\bar{x}))\|_{\mathcal{B}(X)} \le Z_2 r$ for all $r \in (0, r_*]$ and all $x \in \overline{B_r(\bar{x})}$.

The **radii polynomial** associated with $(Y_0, Z_0, Z_2)$ is the quadratic polynomial

$$
p(r) := Y_0 + (Z_0 - 1) r + Z_2 r^2 \qquad (r \ge 0).
$$

(More generally, when the linearized defect is split into finite-dimensional and tail parts $Z_0 + Z_1$, one writes $p(r) = Y_0 + (Z_0 + Z_1 - 1)r + Z_2 r^2$.)

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Day, J.-P. Lessard, and K. Mischaikow, *Validated continuation for equilibria of PDEs*, SIAM J. Numer. Anal. 45(4) (2007), 1398–1424, Section 2, [DOI:10.1137/050645968](https://doi.org/10.1137/050645968).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
