# Upper bound for an avoidance minimum

Let $A$ be a complex
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ with a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$. For every abelian subvariety $B
\subsetneq A$,

$$x(B)\, \delta(A, L, B)^2 \le \frac{2}{\sqrt{3}},$$

and if $\dim A \ge 2$ the bound $2/\sqrt{3}$ can be replaced by $1$. Here $x(B) = (\deg_L B /
\deg_L A)^{1/t}$ is the [degree ratio](degree-ratio.md) of $B$, of codimension $t$, and
$\delta(A, L, B)$ its [avoidance minimum](essential-minimum.md).

This is Proposition 4.4 of Gaudron and Rémond. Their proof (pp. 12–13): $\delta(A, L, B)$ is the
least norm of a nonzero element of the lattice $\Omega_A / \Omega_B$ of the real space $t_A / t_B$
of dimension $2t$, with the quotient norm, so Minkowski's first theorem gives $\delta(A, L, B)^2 \le
\gamma_{2t} \operatorname{covol}(\Omega_A / \Omega_B)^{1/t}$, with $\gamma_{2t}$ the Hermite
constant. The covolume of the quotient lattice is the quotient of the covolumes, and
$\operatorname{covol}(\Omega_A) = h^0(A, L)$, likewise for $B$; with $h^0 = \deg / (\dim)!$ this gives

$$x(B)\, \delta(A, L, B)^2 \le \gamma_{2t} \Bigl(\frac{(g - t)!}{g!}\Bigr)^{1/t}.$$

For $t = 1$, $\gamma_2 = 2/\sqrt{3}$ gives the bound. For $t \ge 2$, $(g - t)!/g! \le 1/t!$; for $t
\in \{2, 3\}$ the values $\gamma_4 = \sqrt{2}$ and $\gamma_6 = 2/3^{1/6}$ give $\gamma_{2t}\,
t!^{-1/t} \le 1$; for $t \ge 4$ Blichfeldt's bound $\gamma_{2t}\, t!^{-1/t} \le \frac{2}{\pi} (t +
1)^{1/t}$ and the [estimate](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/one-add-rpow-one-div-le-pi-div-two.md) $(1 + t)^{1/t} \le \pi/2$ conclude.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The degree ratio of a polarized abelian variety](degree-ratio.md), for $x(B)$
- [Avoidance and essential minima](essential-minimum.md)

## Proof depends on

- [Hermite constants: Minkowski's first theorem and explicit bounds](hermite-constant-bounds.md)
- [Covolume of the lattice of periods](covolume-of-the-period-lattice.md)
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for $h^0 = \deg /
  (\dim)!$ (Riemann–Roch)
- [A numerical bound for Blichfeldt's estimate](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/one-add-rpow-one-div-le-pi-div-two.md), $(1 + t)^{1/t} \le
  \pi/2$ for $t \ge 4$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Proposition 4.4, p. 12, and its proof, pp. 12–13.
