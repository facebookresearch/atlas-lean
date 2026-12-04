# The inductive cylinder extension step

Suppose the earlier cylinder algebra $C_*$ has a cochain tensor presentation as its first source copy tensored with earlier contractible pairs; its difference ideal $I_*$ is the diagonal augmentation kernel. For a new positive generator $v$ of degree $n$ with $dv$ in that earlier source, the cocycle $dv^1-dv^0$ lies in $I_*^{n+1}$. Choose $p\in I_*^n$ with $dp=dv^1-dv^0$. Adjoining the two new copies and $s_v$ of degree $n-1$, with

$$
ds_v=v^1-v^0-p,
$$

gives a cochain algebra. With $z_v=ds_v$, the new algebra is the earlier algebra extended by the new first-copy generator, tensored with the pair $(s_v,z_v)$. Its new difference ideal is again acyclic.

## Proof sketch

The old diagonal sends the differential difference to zero, and $d^2v=0$, so the stated cocycle is in the earlier ideal. Its acyclicity supplies $p$. The new degree-one derivation has square zero on every generator. The triangular change from $v^1$ to $z_v=v^1-v^0-p$ is invertible; after it the differential on $(s_v,z_v)$ is the pair differential. Under the earlier tensor presentation, the differential of the new first-copy generator lies entirely in the first source copy and involves no pair variables. The family contraction therefore contracts the new diagonal kernel. When $n=1$, $s_v$ is polynomial of degree0 and the same contraction applies.

## Depends on

- [Ordered free extensions over a cochain algebra](relative-ordered-free-extension.md)
- [A contractible pair of free generators](contractible-generator-pair.md)

## Proof depends on

- [Changing free generators by earlier terms](triangular-generator-change.md)
- [Projecting away a family of generator pairs](contractible-pair-family-projection.md)
- [Derivations on a free graded-commutative algebra](../algebra-and-generators/derivation-extension-from-generators.md)
- [The square of a degree-one derivation](../algebra-and-generators/odd-derivation-square.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2 and proof pp283–284, specialized to untwisted ordered stages.
