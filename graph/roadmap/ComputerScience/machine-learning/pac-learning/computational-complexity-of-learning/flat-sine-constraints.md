# Flat sine constraints capture existential sine arithmetic

Let $E_{\sin}$ be the set of true existential sentences in the ordered real field with sine, $(\mathbb R,+,\times,<,=,0,1,\sin)$. Terms are built from real variables, $0$, and $1$ by addition, multiplication, and sine. Formulas are built from equality and strict inequality between terms using conjunction, disjunction, and existential quantification. Sentences have no free variables.

Let $F_{\sin}$ be the real feasibility problem for a finite system of constraints of the following forms, where $x,y,z$ are variables and need not be distinct:

$$
x=1,\qquad x+y+z=0,\qquad xy+1=0,\qquad x+\sin(y)=0.
$$

A system is feasible if one real assignment to all variables satisfies every constraint. The empty system is feasible. Both decision problems use finite encodings of their inputs.

**Theorem.** The problems $E_{\sin}$ and $F_{\sin}$ are polynomial-time many-one equivalent: in each direction a polynomial-time map takes yes-instances to yes-instances and no-instances to no-instances.

## Proof

From a flat system, conjoin its constraints and existentially quantify all its variables; use $0=0$ for the empty system. The other direction is the specialization of Lemma 22 to sine. The normal-form construction introduces fresh variables for functional subterms and uses the addition-and-inversion normal form for the ordered-field constraints. Signs can be changed with addition constraints: a fresh variable $z_0$ with $z_0+z_0+z_0=0$ lets $u+v+z_0=0$ impose $u=-v$. Thus, for instance, $xy=1$ is enforced by imposing $u=-y$ and $xu+1=0$.

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Section II, grammar (1) and the language extension (p. 3), and Section IV, Definition 21 and Lemma 22 (pp. 9–10) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1).
