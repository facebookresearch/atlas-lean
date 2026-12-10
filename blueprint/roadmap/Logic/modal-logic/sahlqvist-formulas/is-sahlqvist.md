# Sahlqvist formulas

The Sahlqvist formulas form the smallest class of modal formulas that
contains every Sahlqvist implication, is closed under $\wedge$ and $\Box$, and contains
$\varphi \vee \psi$ whenever $\varphi$ and $\psi$ are Sahlqvist formulas with no atom in common.

## Remarks

The disjointness condition restricts the disjunction rule, not every way of deriving membership.
For example, let $A=(\bot\to p)$. The two copies of $A$ in $A\vee A$ share $p$, so that rule
does not apply. But disjunction abbreviates $\neg A\to A$: here $A$ is positive and $\neg A$
is a negative antecedent, so the implication rule admits the same formula.

Conradie, Goranko and Vakarelov note that the definition in Blackburn, de Rijke and Venema's
*Modal Logic* applies disjunction only to formulas not sharing variables, and that "apparently,
this requirement is unnecessary". Their Lemma 5.1 covers every formula $\varphi$ built from
Sahlqvist implications by $\wedge$, $\vee$ and $\Box$, with no condition on shared atoms: the
formula $\varphi'$ obtained from $\neg\varphi$ by importing the negation over all connectives is a
Sahlqvist antecedent. Since $\varphi'$ is equivalent to $\neg\varphi$, the formula $\varphi$ is
equivalent to the Sahlqvist implication $\varphi' \to \bot$, whose consequent $\bot$ is positive.

$\Diamond$ is not part of this outer closure; it belongs to the grammar of Sahlqvist antecedents.
For example, the boxed Sahlqvist implication $\Box(p \to \Box\Diamond p)$ is a Sahlqvist formula.

## Sources

- W. Conradie, V. Goranko and D. Vakarelov, "Algorithmic correspondence and completeness in modal
  logic. I. The core algorithm SQEMA", *Logical Methods in Computer Science* 2(1:5) (2006),
  doi:10.2168/LMCS-2(1:5)2006, §5.1, p. 20: footnote 3 and Lemma 5.1.
