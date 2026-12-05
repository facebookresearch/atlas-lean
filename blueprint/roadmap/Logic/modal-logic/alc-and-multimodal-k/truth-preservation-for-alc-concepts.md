# Truth preservation for the ALC translation

Fix concept names $N_C$ and role names $N_R$. Take exactly one propositional letter $p_A$ for each
$A\in N_C$, with distinct letters for distinct names, and index the modalities by $N_R$. The map
$t$ from ALC concepts to modal formulas replaces $A$ by $p_A$, preserves $\top,\bot,\neg$,
sends $\sqcap,\sqcup$ to $\wedge,\vee$, and acts on role restrictions by

$$
t(\exists r.C)=\langle r\rangle t(C),\qquad t(\forall r.C)=[r]t(C).
$$

This is a bijection of term languages: on the indicated modal grammar, reversing each constructor
replacement defines its inverse. No identification of logically equivalent terms is needed.

Consider an ALC interpretation $I$ of the concept and role names alone. Its corresponding model
$M_I$ has worlds $\Delta^I$, relations $R_r=r^I$, and valuation $V(p_A)=A^I$. Conversely these
data recover the interpretation on that signature. If individual names are present, only the
reduct that forgets their denotations is recovered. For every concept $C$ and $d\in\Delta^I$,

$$
d\in C^I \quad\Longleftrightarrow\quad M_I,d\models t(C).
$$

Indeed, induction on $C$ matches the atomic and Boolean clauses directly. For $\exists r.C$ the
same $r$-successor witnesses both sides by the induction hypothesis. For $\forall r.C$ the two
sides test every $r$-successor; both are true when there is none.

Consequently, with no TBox assumptions, $C$ is satisfiable iff $t(C)$ is satisfiable in multimodal
$K$, and $C$ is subsumed by $D$ iff $t(C)\to t(D)$ is valid in multimodal $K$: the first assertion
quantifies over some model and point, and the second over every model and point.

## Depends on

- [ALC syntax, semantics and reasoning tasks](../alc-syntax-semantics-and-reasoning-tasks.md)
- [Multimodal formulas and Kripke semantics](multimodal-formulas-and-kripke-semantics.md)

## Proof depends on

None.

## Sources

- F. Baader and C. Lutz, [*Description logic*](https://www.csc.liv.ac.uk/~frank/MLHandbook/13.pdf),
  in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007,
  Chapter 13, §1, p. 758: ALC as a syntactic variant of multimodal $K$. The chapter attributes
  the correspondence to K. Schild, *A correspondence theory for terminological logics: preliminary
  report*, IJCAI 1991.
- M. Krötzsch, F. Simančík and I. Horrocks, [*A description logic primer*](https://arxiv.org/abs/1201.4089v1),
  2012, §§4–5, Tables 1–2: syntax and interpretation of the concept constructors.
