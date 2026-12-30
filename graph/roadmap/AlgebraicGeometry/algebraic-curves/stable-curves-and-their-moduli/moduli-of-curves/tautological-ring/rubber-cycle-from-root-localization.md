# Rubber cycle from the constant term of root localization

Let $g,n\geq0$ be integers with $2g-2+n>0$, and let $A=(a_1,\ldots,a_n)\in\mathbb Z^n$ satisfy $\sum_i a_i=0$. Let $\mu$ and $\nu$ be the labeled partitions given by the positive and absolute negative entries of $A$, let $D$ be their common size, and let $I=\{i:a_i=0\}$. For $r>D$, let $\pi$ and $\mathcal L$ be the universal curve and root on $\overline{\mathcal M}_{g;A}^{r,0}$ and let $\rho_{r,A}$ forget the root and take the coarse pointed curve. The polynomial constant term of the scaled genus-$g$ Chern class pushforward is the double ramification class:

$$
[r^0]\left(r(\rho_{r,A})_*c_g(-R\pi_*\mathcal L)\right)=\mathrm{DR}_g(A)\quad\text{in }A^g(\overline{\mathcal M}_{g,n})_{\mathbb Q}.
$$

Here $[r^0]$ is taken in the polynomial agreeing with the scaled pushforward for all sufficiently large $r$, and the empty profiles at $D=0$ are allowed.

## Depends on

- [Double ramification cycle from rubber stable maps](double-ramification-cycle-from-rubber.md)
- [Moduli of untwisted roots on stable pointed curves](untwisted-roots-on-stable-pointed-curves.md)

## Proof depends on

- [Pixton's class as a constant term of scaled root Chern classes](pixton-class-from-scaled-root-chern-classes.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal M}_{g,n}$](psi-classes-on-mbar-gn.md)

## Proof

Apply relative virtual localization to degree-$D$ maps to the pair $(\mathbb P^1[r],\infty)$, where $\mathbb P^1[r]$ is the $r$-th root stack at $0$. The markings indexed by $\mu$ have monodromy given by their parts modulo $r$ at $0$, the relative markings at $\infty$ have contact orders $\nu$, and the markings indexed by $I$ are ordinary. Let $t$ be the first Chern class of the standard representation of the scaling torus. Equivariant stabilization pushes the virtual class into $A^*(\overline{\mathcal M}_{g,n})_{\mathbb Q}[t]$, since the action on the stable-curve stack is trivial. Its $t^{-1}$ coefficient is zero. Equivalently, multiply by $t$ and extract the coefficient of $s^0$ after setting $s=rt$.

At a stable vertex over $0$, the incident marking monodromies come from the positive parts at that vertex, the zeros, and the negatives of the incident edge degrees. They sum to zero as signed integers: the congruence of the sum follows from the monodromy constraint, and the positive and absolute negative sums are each at most $D<r$. One may use these signed integers instead of residue lifts when taking the constant term of scaled Chern classes. At a negative marking of signed weight $b$, the residue-lift root differs from the signed-lift root by twisting by the negative of that marking divisor. The quotient in the marking exact sequence is a line with first Chern class $b\psi/r$, where $\psi$ is the marking cotangent class. In the scaled codimension-$j$ pushforward, each such line factor changes a contribution of codimension $j-1$ by an explicit factor of $r$, since the scaling gains $r^2$ while the line contributes $1/r$. Repeating this for the distinct negative markings shows that the scaled residue-lift classes are polynomial and have the same constant terms as the signed-lift classes.

In the localization expression after the substitution $s=rt$, the prefactor $t=s/r$ contributes one inverse power of $r$. Each stable vertex over $0$ contributes at least one factor of $r$ after its Chern classes are scaled, and an expanded target contributes a further factor of $r$ from its target-smoothing term. Every positive-degree term in a smoothing cotangent class contributes another factor of $r$. Stability and connectedness leave just two graphs with exactly one compensating factor of $r$: an unexpanded graph with one stable vertex of genus $g$ over $0$, and an expanded graph with one stable rubber vertex of genus $g$ over $\infty$ and no stable vertex over $0$. In the degree-zero case these have no incident positive-degree edges.

In the first graph the covering-degree factors cancel and its $r^0$ contribution is $[r^0]\sum_{j\geq0}\widehat c_j(r,A)s^{g-j}$, with $\widehat c_j(r,A)=r^{2j-2g+1}(\rho_{r,A})_*c_j(-R\pi_*\mathcal L)$. In the second graph the target-smoothing term gives $-\mathrm{DR}_g(A)$. Taking $s^0$ selects $j=g$ in the first contribution. The two contributions sum to zero by equivariant stabilization, which gives the asserted identity.

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, [*Double ramification cycles on the moduli spaces of curves*](https://pmihes.centre-mersenne.org/articles/10.1007/s10240-017-0088-x/), Publ. Math. IHÉS 125 (2017), 221–266, §2.2 for the orbifold-relative target; §§2.3–2.4, Lemma 6 and equation (22), for the fixed loci and virtual localization; §2.5, equations (25)–(29), for the constant-term extraction ([open PDF](https://arxiv.org/pdf/1602.04705), pp. 29–40).
