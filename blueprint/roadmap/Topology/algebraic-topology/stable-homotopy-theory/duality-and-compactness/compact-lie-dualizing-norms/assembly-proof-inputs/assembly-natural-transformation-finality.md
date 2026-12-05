# Finality of the assembly transformation

For any colimit-preserving H:C_S→Sp_U, the assembly map A_S^asm→p_* induces an equivalence of mapping spaces of natural transformations Nat(H,A_S^asm)≃Nat(H,p_*). Thus A_S^asm→p_* is final among colimit-preserving functors over p_*. In particular A_S^asm is the unique colimit-preserving extension of p_* restricted to the compact objects, together with this transformation.

## Proof sketch

Both H and A_S^asm are left Kan extensions of their compact restrictions. The full Kan adjunction identifies Nat(H,p_*) with Nat(H|A_S,p_*|A_S), even though p_* need not preserve colimits. On compact objects A_S^asm≃p_*; using the same adjunction identifies this with Nat(H,A_S^asm). Therefore the space of lifts of each H→p_* through the assembly transformation is contractible. This proves the full finality, including coherent natural transformations, as in NS I.4.1(iii),(v).

## Depends on

- [The assembly fiber preserves all small colimits](assembly-fiber-preserves-all-small-colimits.md)
- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Proof depends on

- [Exact compact restriction determines colimit-preserving functors](exact-compact-restriction-colimit-extension.md)
- [The assembly fiber as a compact-source cohomology colimit](assembly-fiber-compact-source-colimit.md)

## Expansion

1. Show that a colimit-preserving functor $H$ is the pointwise left Kan
   extension of its restriction to compact sources.
2. Compare the two mapping spaces of natural transformations with the
   compact restriction, allowing the target $p_*$ to be non-cocontinuous.
3. Identify this comparison with composition by the assembly map, and
   show that the space of lifts of any transformation to $p_*$ is contractible.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii), (v), finality and uniqueness proof, author p. 29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 4.3.2.16; Proposition 5.3.5.10, pp. 401–402.
