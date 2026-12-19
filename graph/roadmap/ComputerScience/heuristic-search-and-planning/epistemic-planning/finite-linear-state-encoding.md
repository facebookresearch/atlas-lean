# Finite linear epistemic states for cellular configurations

A finite linear state for two agents $a,b$ has worlds $-n,\ldots,n$ for a positive odd integer $n$, with actual world $0$. In the S5 frame the two-element equivalence classes of $a$ are the adjacent pairs $\{i,i+1\}$ with $i$ even; those of $b$ are $\{i,i-1\}$ with $i$ even. Only pairs inside the interval are used; an unpaired world forms a singleton class. The marker $H$ holds exactly at even worlds. Five further atoms $p_1,\ldots,p_5$ are all false at the two ends and their immediate neighbors.

Number the 18 cell symbols $\ell_0,\ldots,\ell_{17}$, taking $\ell_0$ as blank. The formula $\operatorname{enc}(\ell_j)$ specifies the five binary digits of $j$, with $p_1$ the low bit: a digit is one exactly when its atom is true. Section 3.2 states its general encoding clause for a configuration whose finite support word has length strictly less than $2n-3$. The bits at each world encode the corresponding cell, and cells outside the interval are blank.

For the particular initial state $S_\alpha$ assigned to a finite input word $\alpha$, append zero to three blanks until the padded word has length $L$ congruent to $3$ modulo $4$. The construction sets $n=(L+3)/2$, so the *padded word* has length $L=2n-3$. Place its letter $k$ at world $k-(L-1)/2$ for $0\le k<L$, numbering letters from zero. All other worlds carry the blank code.

## Example

The paper's seven-world example has $n=3$. Its three nonblank symbols $\ell_9,\ell_5,\ell_2$ occupy worlds $-1,0,1$, so the support word here has length $3=2n-3$. Their true symbol bits are respectively $\{p_1,p_4\}$, $\{p_1,p_3\}$ and $\{p_2\}$. The actual world $0$ also carries $H$.

## Depends on

- [Pointed S5 states and their valuations](epistemic-planning-problem.md)
- [Cellular configurations](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/configuration.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §2, Definition 1 and the figure convention, p. 4781; §3.2, pp. 4782–4783, finite linear states, seven-world example and construction of $S_\alpha$.
