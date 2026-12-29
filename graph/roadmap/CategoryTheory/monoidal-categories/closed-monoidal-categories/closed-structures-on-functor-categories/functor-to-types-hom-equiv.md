# The exponential bijection for set-valued functors

Let $D$ be a category with objects in universe $u$ and morphisms in universe $v$. For any universe level $w$, let $F,G,H:D\to\mathbf{Set}$ take values in sets in universe $\max(w,v,u)$. Products of functors are [pointwise](../../day-convolution-and-tensor-powers/pointwise-monoidal-structure-on-diagrams/statement.md). Write $\operatorname{Nat}(P,Q)$ for the set of natural transformations from $P$ to $Q$.

Define $E:D\to\mathbf{Set}$ as follows. An element $s\in E(c)$ assigns a function $s_i:F(d)\to H(d)$ to each arrow $i:c\to d$. For every $j:d\to d'$ the family satisfies

$$
H(j)\circ s_i=s_{j\circ i}\circ F(j).
$$

For $r:c\to c'$ and $k:c'\to d$, the action is $(E(r)(s))_k=s_{k\circ r}$. There is a bijection

$$
\operatorname{Nat}(G,E)\cong \operatorname{Nat}(F\times G,H).
$$

It sends $a:G\to E$ to the transformation with component $(x,y)\mapsto (a_c(y))_{\mathrm{id}_c}(x)$ for $x\in F(c)$ and $y\in G(c)$. Its inverse sends $b:F\times G\to H$ to $a$ given by $(a_c(y))_i(x)=b_d(x,G(i)(y))$ for $i:c\to d$ and $x\in F(d)$. The indexing category and the sets of values may be empty.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`CategoryTheory.FunctorToTypes.functorHomEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/FunctorToTypes.lean#L24-L37), with the [families of maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FunctorHom.lean#L35-L55), [action on families and the two directions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FunctorHom.lean#L89-L131) and [cartesian tensor on sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Types/Basic.lean#L23-L31).
