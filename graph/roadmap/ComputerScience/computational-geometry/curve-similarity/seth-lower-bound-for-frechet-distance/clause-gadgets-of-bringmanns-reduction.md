# Clause gadgets of Bringmann's reduction

Fix $\varepsilon = 1/1000$. Let $\varphi$ be a [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md) on the variables $x_1, \dots, x_N$, with $N \ge 2$ even, whose clauses $C_1, \dots, C_M$, $M \ge 1$, have the form $\bigvee_{i \in I} x_i \vee \bigvee_{i \in J} \neg x_i$ with $I, J \subseteq \{1, \dots, N\}$. Split the variables into $V_1 = \{x_1, \dots, x_{N/2}\}$ and $V_2 = \{x_{N/2+1}, \dots, x_N\}$, and for $k \in \{1, 2\}$ let $A_k$ be the set of the $2^{N/2}$ assignments $a : V_k \to \{T, F\}$. For $a \in A_k$ and a clause $C = \bigvee_{i \in I} x_i \vee \bigvee_{i \in J} \neg x_i$, let $\mathrm{sat}(a, C) = T$ if $a(x_i) = T$ for some $i \in I$ with $x_i \in V_k$ or $a(x_i) = F$ for some $i \in J$ with $x_i \in V_k$, and $\mathrm{sat}(a, C) = F$ otherwise. A pair $(a_1, a_2) \in A_1 \times A_2$ satisfies $\varphi$ exactly when, for every $i \in \{1, \dots, M\}$, $\mathrm{sat}(a_1, C_i) = T$ or $\mathrm{sat}(a_2, C_i) = T$.

For $i \in \{0, 1\}$ define the points of the plane

$$
c^i_{1,T} = \left(\tfrac{i}{3}, \tfrac12 - \varepsilon\right), \quad c^i_{1,F} = \left(\tfrac{i}{3}, \tfrac12 + \varepsilon\right), \quad c^i_{2,T} = \left(\tfrac{i}{3}, -\tfrac12 + \varepsilon\right), \quad c^i_{2,F} = \left(\tfrac{i}{3}, -\tfrac12 - \varepsilon\right),
$$

and for $k \in \{1, 2\}$, $a_k \in A_k$ and $i \in \{1, \dots, M\}$ let the *clause gadget* be the point $\mathrm{CG}(a_k, i) = c^{\,i \bmod 2}_{k, \mathrm{sat}(a_k, C_i)}$. Distances are measured in the Euclidean norm $\|\cdot\|$ of the plane.

**Theorem (Bringmann).** Let $a_1 \in A_1$, $a_2 \in A_2$ and $i, j \in \{1, \dots, M\}$. If $i \equiv j \pmod 2$ and at least one of $\mathrm{sat}(a_1, C_i)$ and $\mathrm{sat}(a_2, C_j)$ is $T$, then $\|\mathrm{CG}(a_1, i) - \mathrm{CG}(a_2, j)\| \le 1$. Otherwise $\|\mathrm{CG}(a_1, i) - \mathrm{CG}(a_2, j)\| \ge 1 + 2\varepsilon$.

## Depends on

- [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Proof depends on

None.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the Euclidean norm, partial assignments and $\mathrm{sat}$ (§2, pp. 6–7); the split of the variables, the clause gadgets and Lemma 3.1 with its proof (§3.1, p. 7). <https://arxiv.org/abs/1404.1448v2>
