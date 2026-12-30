# Finite linear update simulates a cellular automaton step

**Lemma.** Let $\Sigma$ be a finite alphabet with blank $\square$, let $B:\Sigma\to\{0,1\}^5$ be an injection coding $\square$ by the all-zero vector, and let $f:\Sigma^3\to\Sigma$ satisfy $f(\square,\square,\square)=\square$. There exists a pointed S5 action $F_f$ for the agents $\{a,b\}$ over the propositions $\{p_1,\ldots,p_5,\heartsuit\}$ such that, for every odd integer $n\ge 1$ and every configuration $c:\mathbb Z\to\Sigma$ blank at all $|k|\ge n-1$, the product update $S_n(c)\otimes F_f$ is defined and is isomorphic as a pointed S5 state to $S_{n+2}(c')$, with the same code $B$, where $c'(k)=f(c(k-1),c(k),c(k+1))$ for all $k\in\mathbb Z$. The action depends only on $B$ and $f$, not on $n$ or $c$.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Finite linear epistemic states](finite-linear-epistemic-state.md)

## Proof depends on

The product-update rule and the alternating equivalence classes in the linked definitions suffice; no additional lemma is needed.

## Expansion

Let $H$ abbreviate $\heartsuit$ and let $\widehat K_x\theta$ mean that some world related by agent $x$ satisfies $\theta$. Take seven events $e_{-3},\ldots,e_3$, with actual event $e_0$. Agent $a$ pairs $e_j$ with $e_{j+1}$ for even $j$ when both indices are present, and agent $b$ pairs $e_j$ with $e_{j-1}$ for even $j$ when both indices are present. Each unpaired event is a singleton for that agent. The precondition of $e_0$ is $\widehat K_a H\land\widehat K_b H$. The three negative-index events have precondition $\neg\widehat K_a H$, and the three positive-index events have precondition $\neg\widehat K_b H$. These tests select precisely the interior, the left endpoint, and the right endpoint, respectively. In particular $e_0$ is applicable at $0$.

At $e_0$ retain $H$. For each $1\le i\le 5$, read the left bit by the formula

$$L_i=(H\land\widehat K_b(\neg H\land p_i))\lor(\neg H\land\widehat K_a(H\land p_i)).$$

Read the right bit by $R_i$, obtained by interchanging $a$ and $b$ in $L_i$. The opposite-parity test excludes the reflexive alternative, leaving exactly the required neighbor. For the postcondition of $p_i$ at $e_0$, use a disjunction over all triples $(x,y,z)\in\Sigma^3$ with $B(f(x,y,z))_i=1$. The disjunct for a triple checks that the left, current, and right bit vectors, given by the formulas $L_j$, the propositions $p_j$, and the formulas $R_j$ for $1\le j\le 5$, are exactly $B(x)$, $B(y)$, and $B(z)$, respectively. An empty disjunction is false. Hence the postcondition implements the $i$th output bit on valid codes without adding propositions. Each event other than $e_0$ sets all five symbol bits to false. Events $e_{-2},e_2$ set $H$ to true, and the other noncentral events leave it unchanged.

The product pairs $(k,e_0)$ at interior worlds map to $k$. The three pairs from the left endpoint, in event order $e_{-3},e_{-2},e_{-1}$, map to $-n-2,-n-1,-n$; the three from the right endpoint in event order $e_1,e_2,e_3$ map to $n,n+1,n+2$. Links inside the old interior come from the old world relations, and links within each group of three come from the event relations. The left group joins the interior by a $b$-link from $(-n,e_{-1})$ to $(-n+1,e_0)$; the right group joins by an $a$-link from $(n-1,e_0)$ to $(n,e_1)$. These are all the nonreflexive links, since a product link must be present in both coordinates. The map therefore preserves the alternating relations and the point, and the parity assignments match the new indices. The interior symbol bits implement $f$, while $c'$ is blank at every $|k|\ge n$ because the three old cells used there are all blank. The six noncentral product pairs therefore also have the required symbol valuations.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat, and François Schwarzentruber, “Small Undecidable Problems in Epistemic Planning,” *IJCAI 2018*, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §2, Definitions 2–3; §3.1, Definitions 5–6; §3.3, Figure 3 (p. 4783) and the construction of the cellular-step action.
