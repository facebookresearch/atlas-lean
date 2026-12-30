# Curves of Bringmann's reduction and their close vertex pairs

Take $\varepsilon$, $\varphi$, $A_1$, $A_2$ and the points $c^i_{k,x}$ of [clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md), and the points $r_1$, $r_2$, the assignment gadgets $\mathrm{AG}(a_k)$ and the concatenation $\circ$ of finite sequences of points of [assignment gadgets of Bringmann's reduction](assignment-gadgets-of-bringmanns-reduction.md). Define the control points

$$
s_1 = \left(-\tfrac13, \tfrac15\right), \quad t_1 = \left(\tfrac13, \tfrac15\right), \quad s_2 = \left(-\tfrac13, 0\right), \quad t_2 = \left(\tfrac13, 0\right), \quad s^*_2 = \left(-\tfrac13, -\tfrac45\right), \quad t^*_2 = \left(\tfrac13, -\tfrac45\right).
$$

List $A_1$ in any order as $a_1^{(1)}, \dots, a_1^{(L)}$ and $A_2$ in any order as $a_2^{(1)}, \dots, a_2^{(L)}$, with $L = 2^{N/2}$, and let

$$
P_1 = (s_1) \circ \mathrm{AG}(a_1^{(1)}) \circ (t_1) \circ \dots \circ (s_1) \circ \mathrm{AG}(a_1^{(L)}) \circ (t_1), \qquad P_2 = (s_2, s^*_2) \circ \mathrm{AG}(a_2^{(1)}) \circ \dots \circ \mathrm{AG}(a_2^{(L)}) \circ (t^*_2, t_2).
$$

The points that can occur in $P_1$ and in $P_2$ form the sets $Q_1 = \{s_1, t_1, r_1, c^0_{1,T}, c^0_{1,F}, c^1_{1,T}, c^1_{1,F}\}$ and $Q_2 = \{s_2, t_2, s^*_2, t^*_2, r_2, c^0_{2,T}, c^0_{2,F}, c^1_{2,T}, c^1_{2,F}\}$. Distances are measured in the Euclidean norm $\|\cdot\|$ of the plane.

**Theorem (Bringmann).** No pair $(q_1, q_2) \in Q_1 \times Q_2$ has $1 \lt \|q_1 - q_2\| \le 1 + \varepsilon$. The pairs $(q_1, q_2) \in Q_1 \times Q_2$ with $\|q_1 - q_2\| \le 1$ are exactly the following:

- $(q, s_2)$ and $(q, t_2)$ for every $q \in Q_1$;
- $(s_1, q)$ for every $q \in Q_2 \setminus \{t^*_2\}$, and $(t_1, q)$ for every $q \in Q_2 \setminus \{s^*_2\}$;
- $(r_1, r_2)$;
- $(c^i_{1,x}, c^i_{2,y})$ for $i \in \{0, 1\}$ and $x, y \in \{T, F\}$ not both equal to $F$.

## Depends on

- [Clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md)
- [Assignment gadgets of Bringmann's reduction](assignment-gadgets-of-bringmanns-reduction.md)

## Proof depends on

None.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the Euclidean norm (§2, p. 6); the control points, the curves $P_1$ and $P_2$, the sets $Q_1$ and $Q_2$, and Lemma 3.3 with its proof (§3.1, pp. 8–9). <https://arxiv.org/abs/1404.1448v2>
