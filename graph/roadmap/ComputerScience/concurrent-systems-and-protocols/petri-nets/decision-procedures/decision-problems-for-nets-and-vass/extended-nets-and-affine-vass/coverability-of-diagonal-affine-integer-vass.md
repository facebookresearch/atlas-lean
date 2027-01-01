# Coverability for integer VASS with diagonal affine updates is undecidable in dimension four

Integer vector addition systems whose transitions apply affine maps with diagonal matrices to counters ranging over $\mathbb{Z}$ have an undecidable coverability problem already with four counters, and an undecidable reachability problem already with two.

**Setting (Haase and Halfon).** For a set $\mathfrak{A}$ of integer $d \times d$ matrices, a *$d$-dimensional integer register machine over $\mathfrak{A}$* is $\mathcal{A} = (Q, \Sigma, d, \Delta, \tau)$ with a finite set of control states $Q$, a finite alphabet $\Sigma$, transitions $\Delta \subseteq Q \times \Sigma \times Q$, and a map $\tau$ assigning to each letter $a$ an affine transformation $\tau(a)(\vec{v}) = A\vec{v} + \vec{b}$ with $A \in \mathfrak{A}$ and $\vec{b} \in \mathbb{Z}^d$. Configurations are pairs $q(\vec{v}) \in Q \times \mathbb{Z}^d$, and a transition $(q, a, q')$ leads from $q(\vec{v})$ to $q'(\tau(a)(\vec{v}))$; counters may take negative values. *Reachability* asks, given $\mathcal{A}$ and configurations $q(\vec{v})$, $q'(\vec{v}')$, whether $q(\vec{v})$ reaches $q'(\vec{v}')$; *coverability* asks whether $q(\vec{v})$ reaches $q'(\vec{z})$ for some $\vec{z} \in \mathbb{Z}^d$ with $\vec{z} \ge \vec{v}'$ componentwise. Let $\mathfrak{D}_d$ be the set of diagonal integer $d \times d$ matrices.

**Theorem (Haase and Halfon).**

1. Reachability for integer register machines over $\mathfrak{D}_2$ is undecidable.
2. Coverability for integer register machines over $\mathfrak{D}_d$ is undecidable already for $d = 4$.

Clause 1 is due to J. Reichert (PhD thesis, 2015); Haase and Halfon repeat his argument, and Blondin, Haase, Mazowiecki and Raskin present it in the proof of Proposition 6.3 of their refereed article, with the matrices $I$, $\mathrm{diag}(2, 1)$ and $\mathrm{diag}(1, 2)$, which are diagonal. Reachability over $\mathfrak{D}_1$ is decidable, and the source leaves coverability over $\mathfrak{D}_2$ and $\mathfrak{D}_3$ open.

## Depends on


- [Vector addition systems](../../../vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Transition](transition.md)
- [Configuration](configuration.md)
- [Step](step.md)
- [Reachable](reachable.md)

## Proof depends on


- [The Post correspondence problem is undecidable over the binary alphabet](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Diagonal affine reachability reduces to coverability with twice as many counters](diagonal-reachability-to-coverability.md)
- [Leading-one binary encoding distinguishes the words stored by two affine counters](leading-one-binary-counter-encoding.md)
- [The Post correspondence problem](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Expansion

Clause 1 still requires the finite-control reduction from binary Post correspondence to two-counter reachability. For an instance $(u_i,v_i)_{i=1}^n$, represent each choice $u_i\widetilde v_i$ by a path, accounting for empty labels. Force a first choice on a path from a separate start state $q_s$ to the hub $q_0$, and permit further choices on paths from $q_0$ back to itself. The encoding lemma gives the counter values at the hub when the initial pair is $(1,1)$. The remaining proof must verify that the exit from $q_0$ to a separate final state $q_f$ and the subsequent $\#$-loop, which subtracts $(1,1)$ at each iteration, give a run from $q_s(1,1)$ to $q_f(0,0)$ exactly when a nonempty sequence of choices has matching concatenations. Starting at $(0,0)$ instead would lose leading zeros: the single pair $(01,1)$ has no solution, but one choice produces the counter pair $(1,1)$ from that initialization.

For clause 2, apply the signed-copy reduction with $d=2$ to the two-counter reachability instances from clause 1. This preserves diagonal updates and gives four counters.

## Sources

- Christoph Haase and Simon Halfon, *Integer Vector Addition Systems with States*, Reachability Problems (RP 2014), Lecture Notes in Computer Science 8762, Springer, 2014, pp. 112–124, https://doi.org/10.1007/978-3-319-11439-2_9; the definition of integer register machines and their decision problems, and the undecidability lemma for diagonal matrices with its proof in the appendix, read in arXiv:1406.2590v2. Locators in arXiv:1406.2590v2: Lemma 4 and its restatement as Lemma 15 with the proof in the appendix.
- Michael Blondin, Christoph Haase, Filip Mazowiecki and Mikhail Raskin, *Affine Extensions of Integer Vector Addition Systems with States*, Logical Methods in Computer Science 17(3), article 1, 2021, https://doi.org/10.46298/lmcs-17(3:1)2021; read as arXiv:1909.12386v3, which carries the journal's pagination: the proof of Proposition 6.3 (Reichert's reduction from the Post correspondence problem over $\{0, 1\}$ with the matrices $I$, $D_1 = \mathrm{diag}(2, 1)$, $D_2 = \mathrm{diag}(1, 2)$ and an artificial leading $1$), for clause 1.
