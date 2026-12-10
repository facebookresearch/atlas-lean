# Local invariant cycle theorem

For a projective (or Kähler) semistable degeneration $f : \mathcal{X} \to \Delta$ over the disk, every monodromy-invariant cohomology class in $H^k(X_t, \mathbb{Q})^{\pi_1(\Delta^*)} = \ker(N)$ lies in the image of the restriction map $H^k(\mathcal{X}, \mathbb{Q}) \cong H^k(X_0, \mathbb{Q}) \to H^k(X_t, \mathbb{Q})$.

Let $f : \mathcal{X} \to \Delta$ be a projective (or Kähler) semistable degeneration of complex manifolds over the unit disk $\Delta$ with smooth generic fiber $X_t$ ($t \in \Delta^*$), reduced simple normal crossing central fiber $X_0$, and monodromy operator $T = \exp(N)$ acting on $H^k(X_t, \mathbb{Q}) \cong H^k(X_\infty, \mathbb{Q})$. Because $\mathcal{X}$ deformation-retracts onto $X_0$ (Clemens), $H^k(\mathcal{X}, \mathbb{Q}) \cong H^k(X_0, \mathbb{Q})$, and the specialization map $i^* : H^k(X_0, \mathbb{Q}) \to H^k(X_\infty, \mathbb{Q})$ is a morphism of mixed Hodge structures landing in $\ker(N) = H^k(X_\infty, \mathbb{Q})^T$.

**Local invariant cycle theorem (Clemens 1977; Steenbrink 1976).** For every integer $k \ge 0$, the sequence

$$H^k(X_0, \mathbb{Q}) \xrightarrow{\;i^*\;} H^k(X_\infty, \mathbb{Q}) \xrightarrow{\;N\;} H^k(X_\infty, \mathbb{Q})(-1)$$

is exact: equivalently, $\operatorname{im}(i^* : H^k(\mathcal{X}, \mathbb{Q}) \to H^k(X_t, \mathbb{Q})) = \ker(N) = H^k(X_t, \mathbb{Q})^{\pi_1(\Delta^*)}$.

In particular, the monodromy-invariant subspace $\ker(N) \subseteq H^k(X_\infty, \mathbb{Q})$ inherits its mixed Hodge structure as a quotient of $H^k(X_0, \mathbb{Q})$ and therefore has all weights at most $k$ (reflecting the fact that $\mathrm{Gr}^W_m \ker(N) = 0$ for $m > k$ by the Hard Lefschetz property of $N$ on $W_\bullet(N)$).

## Depends on

- [Semistable degeneration and Steenbrink's mixed Hodge complex](semistable-degeneration-and-steenbrink-complex.md)
- [Deligne's mixed Hodge structure on singular complex algebraic varieties](deligne-mhs-on-singular-varieties.md)
- [Monodromy theorem and monodromy weight filtration](../variations-of-hodge-structure/monodromy-theorem-and-weight-filtration.md)

## Proof depends on

- [Semistable degeneration and Steenbrink's mixed Hodge complex](semistable-degeneration-and-steenbrink-complex.md)
- [Deligne's mixed Hodge structure on singular complex algebraic varieties](deligne-mhs-on-singular-varieties.md)
- [Monodromy theorem and monodromy weight filtration](../variations-of-hodge-structure/monodromy-theorem-and-weight-filtration.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)

## Sources

- C. H. Clemens, *Degeneration of Kähler manifolds*, [Duke Math. J. 44 (1977), 215–290](https://doi.org/10.1215/S0012-7094-77-04410-6), §4, Theorem 4.4.
- J. H. M. Steenbrink, *Limits of Hodge structures*, [Invent. Math. 31 (1976), 229–257](https://doi.org/10.1007/BF01403146), §5, Theorem 5.12.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §11.3, Corollary 11.44.
