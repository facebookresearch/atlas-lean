# Batched Fourier transforms and the joint error border

Let $K$ be a field with algebraic closure $\overline K$, and let $I$ and $O$ be finite sets of inputs and outputs.

**Circuits and gate complexity.** A *binary linear gate* over a set $W$ of wires forms $au+bv$ from two wires $u,v\in W$, possibly equal, with coefficients $a,b\in K$. A *readout* is either zero or $cw$ for one wire $w$ and a coefficient $c\in K$. A *circuit* with $s$ gates consists of gates $1,\dots,s$, where gate $k$ is a binary linear gate over the inputs and gates $1,\dots,k-1$, together with one readout for each output over the inputs and all $s$ gates. It realizes the $O\times I$ matrix whose column $i$ lists the outputs on the $i$-th standard basis input. The *gate complexity* $s(M)$ of $M\in K^{O\times I}$ is the least $s$ such that some circuit with $s$ gates realizes $M$. Readouts cost nothing, so copying, permuting and scaling wires is free.

**Feedback transfers.** A *binary feedback system* with $s$ states has, for each state, one binary linear gate over the inputs and all $s$ states (its own state included), and one readout over the inputs and the states for each output. Its coefficient matrices are $A\in K^{s\times s}$ and $B\in K^{s\times I}$, whose row $i$ holds the coefficients of the states and of the inputs in the gate of state $i$ (the two coefficients are added when both wires of a gate are the same), and $C\in K^{O\times s}$ and $D\in K^{O\times I}$, the readout coefficients of the states and of the inputs. The system is *regular* if $\det(I-A)\ne0$, and its *transfer* is $D+C(I-A)^{-1}B$. A matrix over $K$ is a *feedback transfer with at most $S$ states* if it is the transfer of a regular binary feedback system over $K$ with some number $s\le S$ of states.

**Borders.** Polynomials below have coefficients in $\overline K$ and one variable for each entry of an $O\times I$ matrix. A matrix $M\in K^{O\times I}$ is in the *geometric border with at most $S$ states* if every such polynomial that vanishes at every feedback transfer over $\overline K$ with at most $S$ states also vanishes at the image of $M$ in $\overline K^{O\times I}$. For reals $r$ and $t$, $M$ is in the *joint error border with at most $S$ states, rank budget $r$ and support budget $t$* if every such polynomial that vanishes at every sum $A'+B'+Z'$ of matrices over $\overline K$, where $A'$ is a feedback transfer over $\overline K$ with at most $S$ states, $\operatorname{rank}B'\le r$ and $Z'$ has at most $t$ nonzero entries, also vanishes at the image of $M$. The rank and the number of nonzero entries are those of the whole $O\times I$ matrix.

**Batches.** For a finite abelian group $G$, written additively, of order $n$, write $\widehat G$ for the group homomorphisms $G\to K^\times$. The field $K$ is *admissible* for $G$ if $n\ne0$ in $K$ and $K$ contains a primitive root of unity whose order is the exponent of $G$. The *forward transform* is the matrix with rows indexed by $\widehat G$, columns by $G$, and entry $\chi(g)$; the *normalized inverse* has rows indexed by $G$, columns by $\widehat G$, and entry $n^{-1}\chi(-g)$. A *Fourier block* of order $n$ over $K$ consists of a finite abelian group $G$ for which $K$ is admissible, bijections $p:\{0,\dots,n-1\}\to G$ and $q:\{0,\dots,n-1\}\to\widehat G$, and a direction. Its matrix is the $n\times n$ matrix with entry $q(i)(p(j))$ in row $i$ and column $j$ for the forward direction, and $n^{-1}q(j)(-p(i))$ for the inverse direction. For Fourier blocks $B_1,\dots,B_J$ of order $n$ over $K$, the *batch matrix* is the $Jn\times Jn$ block-diagonal matrix whose $j$-th diagonal block is the matrix of $B_j$ and whose other entries are zero. The groups and the directions may differ from block to block, while all blocks share the field $K$.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [binary linear circuits, gate complexity, feedback systems and the geometric border](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L64-L200), [characters, admissible fields and the two transforms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L202-L225), and [Fourier blocks, batch matrices, entry counts and the joint error border](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L250-L290), the definitions of the pinned statement of `batchedFourierComplexity`.
