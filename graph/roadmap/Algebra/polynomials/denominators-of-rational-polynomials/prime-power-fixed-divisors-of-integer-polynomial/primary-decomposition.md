# The primary decomposition of the fixed-divisor ideal

Let $p$ be a positive prime integer, let $n\geq 1$ be an integer, and set $R=\mathbb Z[X]$. Define

$$I_{p^n}=\{f\in R: p^n\mid f(a)\text{ for every }a\in\mathbb Z\}.$$

For each $j\in\{0,\ldots,p-1\}$, let $C_j=\{i\in\{0,\ldots,p^n-1\}:i\equiv j\pmod p\}$ and set

$$Q_{n,j}=\bigcap_{i\in C_j}(p^n,X-i),\qquad M_j=(p,X-j).$$

Then

$$I_{p^n}=\bigcap_{j=0}^{p-1}Q_{n,j}=\prod_{j=0}^{p-1}Q_{n,j}.$$

The intersection is a minimal primary decomposition: each $Q_{n,j}$ is primary with radical $M_j$, the radicals are distinct, and no component can be omitted. The $M_j$ are maximal and are exactly the minimal primes over $I_{p^n}$, so there are no embedded components.

## Depends on

- [Integer polynomials with all values divisible by a prime power](prime-power-value-ideal.md)
- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [Primary ideals and their specified radicals](../../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Minimal primary decompositions of ideals](../../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/minimal-decomposition.md)

## Proof

Write $\mathbb Z_p$ for the ring of $p$-adic integers and $\operatorname{Int}(\mathbb Z)=\{f\in\mathbb Q[X]: f(\mathbb Z)\subseteq\mathbb Z\}$. The characterization by $p$-adic values gives

$$p^n\operatorname{Int}(\mathbb Z)=\bigcap_{\alpha\in\mathbb Z_p}\{f\in\operatorname{Int}(\mathbb Z):f(\alpha)\in p^n\mathbb Z_p\}.$$

Contracting the left side to $R$ gives $I_{p^n}$, since $f/p^n$ is integer-valued exactly when all integer values of $f$ are divisible by $p^n$. Contraction commutes with intersection. For each $\alpha\in\mathbb Z_p$, the contracted evaluation ideal is $(p^n,X-i)$, where $i$ is the unique representative of $\alpha$ modulo $p^n$ in $\{0,\ldots,p^n-1\}$. Every such representative occurs, so $I_{p^n}$ is the intersection of these $p^n$ ideals. The sets $C_j$ partition the representatives, giving the intersection of the $Q_{n,j}$.

For $i\in C_j$, the contracted ideal $(p^n,X-i)$ is $M_j$-primary. Each $C_j$ is finite and contains $j$, so the intersection defining $Q_{n,j}$ is primary with radical $M_j$. The map $R\to\mathbb Z/p\mathbb Z$ given by $f\mapsto f(j)\bmod p$ is surjective with kernel $M_j$, proving maximality. If $j\neq k$ are among the chosen representatives modulo $p$, then $X-j$ belongs to $M_j$ but not to $M_k$, since $k-j$ is nonzero modulo $p$.

The Hilbert basis theorem makes $R$ Noetherian because $\mathbb Z$ is Noetherian. The distinct maximal radicals therefore give pairwise comaximal components. For two comaximal ideals $A,B$ of $R$, write $1=a+b$ with $a\in A$ and $b\in B$; then $x=xa+xb\in AB$ for every $x\in A\cap B$, so $A\cap B=AB$. If $B$ is comaximal with each of finitely many ideals $A_i$, choose an element of each $A_i$ congruent to $1$ modulo $B$. Their product is still congruent to $1$ modulo $B$, so $B$ is comaximal with the product of the $A_i$. This proves the intersection–product equality by induction.

The residue-class intersection is irredundant by the omitted-class witness. Finally, any prime containing $I_{p^n}=\prod_jQ_{n,j}$ contains some $Q_{n,j}$ and therefore contains its radical $M_j$. By maximality the prime equals $M_j$. Conversely, every $M_j$ contains $I_{p^n}$. Thus all primes over $I_{p^n}$ are minimal.

## Proof depends on

- [Value conditions at individual p-adic integers](adic-value-ideals.md)
- [Contracting a prime-power condition to a single residue class](one-residue-class.md)
- [Finite intersections with a common primary radical](../../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/intersection.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../../RingTheory/noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Primary ideals with distinct maximal radicals are comaximal](comaximal-primary-ideals.md)
- [The residue-class intersection is irredundant](residue-class-irredundancy.md)

## Sources

- Giulio Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/html/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242. See §2, Lemma 2.1, for the maximal ideals, and §3, equations (1)–(2), Lemma 3.1, Remark 2, equation (4), and the minimality and coprimality discussion immediately following it.
