# Clemens–Schmid exact sequence

For a projective (or Kähler) semistable degeneration $f : \mathcal{X} \to \Delta$ of relative dimension $n$, the cohomology and homology of the central fiber $X_0$ and the limiting mixed Hodge structure $H^*(X_\infty, \mathbb{Q})$ fit into a long exact sequence of mixed Hodge structures mediated by the monodromy logarithm $N$.

Let $f : \mathcal{X} \to \Delta$ be a projective (or Kähler) semistable degeneration of complex manifolds of relative complex dimension $n \ge 0$ (so $\dim_{\mathbb{C}} \mathcal{X} = n + 1$), with reduced simple normal crossing central fiber $X_0$ and limiting mixed Hodge structure $H^k(X_\infty) = (H^k(X_\infty, \mathbb{Q}), W_\bullet(N), F_\infty^\bullet)$. Give the homology $H_m(X_0) = H_m(X_0, \mathbb{Q}) \cong H^m(X_0, \mathbb{Q})^\vee$ the dual mixed Hodge structure (weights in $[-m, 0]$).

**Theorem (Clemens 1977; Morrison 1984; Peters–Steenbrink Theorem 11.43).** There is a long exact sequence of morphisms of rational mixed Hodge structures (each of Hodge type $(0,0)$ with the indicated Tate twists):

$$\cdots \longrightarrow H_{2n+2-k}(X_0)(-n-1) \xrightarrow{\;\alpha\;} H^k(X_0) \xrightarrow{\;i^*\;} H^k(X_\infty) \xrightarrow{\;N\;} H^k(X_\infty)(-1) \xrightarrow{\;\beta\;} H_{2n-k}(X_0)(-n-1) \xrightarrow{\;\alpha\;} H^{k+2}(X_0) \longrightarrow \cdots$$

where:

- $\alpha$ is the composition of Lefschetz duality $H_{2n+2-k}(X_0)(-n-1) \cong H^k(\mathcal{X}, \partial \mathcal{X})$ with the natural map $H^k(\mathcal{X}, \partial \mathcal{X}) \to H^k(\mathcal{X}) \cong H^k(X_0)$;
- $i^*$ is the specialization pullback $H^k(X_0) \cong H^k(\mathcal{X}) \to H^k(X_\infty)$;
- $N = \log(T)$ is the monodromy logarithm;
- $\beta$ is induced by the Wang sequence boundary $H^k(X_\infty)(-1) \to H^{k+1}(\mathcal{X}^*) \to H^{k+2}(\mathcal{X}, \mathcal{X}^*) \cong H_{2n-k}(X_0)(-n-1)$.

Equivalently, without explicit Tate twists, $\alpha, i^*, N, \beta$ are morphisms of mixed Hodge structures of Hodge types $(n+1, n+1)$, $(0,0)$, $(-1,-1)$, and $(-n,-n)$ respectively. Because every morphism in $\mathrm{MHS}_{\mathbb{Q}}$ is strict, taking $\mathrm{Gr}^W_m$ yields exact sequences of pure Hodge structures controlling the cohomology of $X_0$ from the weight filtration $W_\bullet(N)$ on $H^*(X_\infty)$ (for instance, Kulikov's classification of semistable degenerations of K3 surfaces).

## Expansion

A full expansion should decompose the proof into:

- Construction of Clemens's deformation retraction $\mathcal{X} \to X_0$ and the topological Wang exact sequence on $\mathcal{X}^* = \mathcal{X} \setminus X_0$ comparing $H^*(\mathcal{X}^*)$ with $\ker(N)$ and $\operatorname{coker}(N)$ on $H^*(X_\infty)$.
- Compatibility of the topological long exact sequence of the pair $(\mathcal{X}, \mathcal{X}^*)$ and Lefschetz duality $H^k(\mathcal{X}, \mathcal{X}^*) \cong H_{2n+2-k}(X_0)(-n-1)$ with the mixed Hodge structures on $H^*(X_0)$, $H_*(X_0)$, and Steenbrink's complex $H^*(X_\infty)$.
- Proof of exactness at $H^k(X_\infty)$ (the local invariant cycle theorem) and at $H^k(X_\infty)(-1)$ via strictness and weight-graded purity from Steenbrink's spectral sequence (or the BBD decomposition theorem for $Rf_* \mathbb{Q}_{\mathcal{X}}$).

## Depends on

- [Semistable degeneration and Steenbrink's mixed Hodge complex](semistable-degeneration-and-steenbrink-complex.md)
- [Local invariant cycle theorem](local-invariant-cycle-theorem.md)
- [Deligne's mixed Hodge structure on singular complex algebraic varieties](deligne-mhs-on-singular-varieties.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)

## Proof depends on

- [Semistable degeneration and Steenbrink's mixed Hodge complex](semistable-degeneration-and-steenbrink-complex.md)
- [Local invariant cycle theorem](local-invariant-cycle-theorem.md)
- [Deligne's mixed Hodge structure on singular complex algebraic varieties](deligne-mhs-on-singular-varieties.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)

## Sources

- C. H. Clemens, *Degeneration of Kähler manifolds*, [Duke Math. J. 44 (1977), 215–290](https://doi.org/10.1215/S0012-7094-77-04410-6), §4–§5.
- D. R. Morrison, *The Clemens–Schmid exact sequence and applications*, in *Topics in Transcendental Algebraic Geometry*, [Ann. of Math. Stud. 106, Princeton Univ. Press, 1984, pp. 101–119](https://doi.org/10.1515/9781400881659-009), §1, pp. 108–110.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §11.3, Theorem 11.43.
