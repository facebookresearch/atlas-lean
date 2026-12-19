# Infinite linear S5 states for binary configurations

For a binary configuration $c\colon\mathbb Z\to\{0,1\}$, its infinite linear state $S_c$ has worlds $\mathbb Z$, actual world $0$, $Ag=\{a,b\}$ and propositions $H,p$. The equivalence classes of the two relations are, for $k\in\mathbb Z$,

$$
R_a:\ \{2k,2k+1\},\qquad R_b:\ \{2k-1,2k\}.
$$

Thus each world sees itself under both relations. At world $i$, the proposition $H$ holds exactly when $i$ is even, and $p$ holds exactly when $c(i)=1$. There is no periodicity requirement on $c$.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Cellular automata on $\mathbb{Z}^d$](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/cellular-automata-on-z-d.md)

## Proof depends on

None.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §4.2 (p. 4784), the definitions of the infinite linear state and $S_c$. Here $H$ denotes the parity proposition drawn as a heart.
