# Ergodicity of the specular billiard flow in an irrational triangle

Let $Q\subset\mathbb C$ be the open interior of the convex hull of three affinely independent vertices $v_i$, numbered cyclically modulo $3$. Suppose at least one angle between $v_{i+1}-v_i$ and $v_{i+2}-v_i$, divided by $\pi$, is irrational. On the ambient phase space $\mathbb C\times S^1$, let $\mu$ be normalized area restricted to $Q$ times the pushforward of $d\theta/(2\pi)$ on $[0,2\pi)$ by $\theta\mapsto e^{i\theta}$.

A regular chain has bilateral collision times $t_n$ strictly increasing and unbounded at each end, with $t_0<0<t_1$. At each index $n$ it records a collision point $p_n$, the side index $j_n\in\{0,1,2\}$ whose open segment from $v_{j_n}$ to $v_{j_n+1}$ contains $p_n$, and an outgoing unit direction $d_n\in S^1$. The tangent is the derived vector $e_n=v_{j_n+1}-v_{j_n}$, not extra data. On $[t_n,t_{n+1})$ the state is $(p_n+(t-t_n)d_n,d_n)$; the open flight stays in $Q$ and joins the two collision points. At each collision $d_n=(e_n/\overline{e_n})\overline{d_{n-1}}$. The initial point and direction equal this state at time $0$. At a singular input with no such chain, use the input as the state at all times.

The claim is that $\mu$ is a probability, almost every input has a regular chain, and any two chains for the same input are equal, even without an almost-everywhere qualification on uniqueness. Each resulting map $B_t$ preserves $\mu$; for each pair $s,t\in\mathbb R$, $B_{s+t}=B_s\circ B_t$ modulo a $\mu$-null set. Every measurable $A$ invariant modulo null sets under all $B_t$ has measure $0$ or $1$. This is **ergodicity** of the flow, not weak mixing and not a statement about the collision map alone.

## Depends on

- [Billiard maps and phase measure of a triangle](billiard-flow-in-a-triangle/billiard-maps-of-a-triangle.md)

## Proof depends on

- [A phase point has at most one regular billiard chain](billiard-flow-in-a-triangle/uniqueness-of-regular-chains.md)
- [Almost every phase point of a triangle has a regular billiard chain](billiard-flow-in-a-triangle/existence-of-regular-chains.md)
- [Unfolding a billiard chain into a straight line](billiard-flow-in-a-triangle/unfolding-a-billiard-chain.md)
- [Flow law for the billiard maps of a triangle](billiard-flow-in-a-triangle/flow-law-of-the-billiard-maps.md)
- [The billiard maps of a triangle preserve phase measure](billiard-flow-in-a-triangle/billiard-maps-preserve-phase-measure.md)

## Expansion

This node is still to be broken down. What it rests on is on the pages listed above; what remains is the argument that uses the irrational angle.
A good expansion states and links the steps of that argument, and in particular

- the passage from a set that is invariant up to null sets under each $B_t$ to a set that is invariant along the regular chains of almost every phase
  point;
- the use of the irrational angle, in a form that applies to each triangle that has one, without a condition of genericity on the triangle.

## Sources

- OpenAI, [Comparator statement and definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IrrationalTriangleBilliard.lean#L19-L121) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/150.md).
- OpenAI, [Ergodicity of triangular billiards with an irrational angle](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026.pdf) (September 25, 2026), accompanying preprint. The comparator above specifies the selected formal scope.
- The source is an unrefereed preprint.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
