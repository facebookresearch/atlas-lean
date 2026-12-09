# Literal-flip satisfaction restoration for RAT clauses

If a clause $(\ell \vee C)$ has the RAT property on pivot literal $\ell$ with respect to $F$, and a truth assignment $\alpha$ satisfies $F$ while falsifying $(\ell \vee C)$, then flipping the value of the variable of $\ell$ yields an assignment $\alpha'$ satisfying $F \cup \{\ell \vee C\}$.

Let $F$ be a finite CNF formula, let $C' = (\ell \vee C)$ be a non-tautological clause containing a designated pivot literal $\ell$ (with $\ell \notin C$ and $\bar{\ell} \notin C$), and suppose $C'$ has the *Resolution Asymmetric Tautology* (RAT) property on $\ell$ with respect to $F$: for every clause $D \in F$ containing $\bar{\ell}$, the resolvent $C \vee (D \setminus \{\bar{\ell}\})$ is either tautological or RUP with respect to $F$.

**Lemma (Järvisalo–Heule–Biere).** Let $\alpha$ be any truth assignment satisfying $F$ such that $\alpha(\ell \vee C) = \bot$. Define the flipped truth assignment $\alpha' := \alpha[\mathrm{var}(\ell) \mapsto \mathrm{pol}(\ell)]$ that agrees with $\alpha$ on all variables other than $\mathrm{var}(\ell)$ and sets $\alpha'(\ell) = \top$. Then $\alpha'$ satisfies $F \cup \{\ell \vee C\}$.

**Proof.** Immediately $\alpha'(\ell \vee C) = \top$ because $\alpha'(\ell) = \top$. Consider any clause $D \in F$. If $\bar{\ell} \notin D$, then every literal of $D$ satisfied by $\alpha$ remains satisfied by $\alpha'$ (since $\alpha$ already set $\ell$ to $\bot$, flipping $\ell$ to $\top$ cannot falsify any literal other than $\bar{\ell}$), so $\alpha'(D) = \top$. Now suppose $\bar{\ell} \in D$, and write $D = \bar{\ell} \vee D'$. By the RAT hypothesis, the resolvent $R = C \vee D'$ is either a tautology or RUP with respect to $F$. In either case, $F \models R$ (using RUP soundness in the non-tautological case), so $\alpha(R) = \top$ since $\alpha \models F$. Because $\alpha(\ell \vee C) = \bot$, we have $\alpha(C) = \bot$, so $\alpha(D') = \top$. Since neither $\ell$ nor $\bar{\ell}$ occurs in $D'$ (any occurrence of $\ell$ in $D'$ would make $D$ tautological and automatically satisfied by $\alpha'$), $\alpha'$ agrees with $\alpha$ on $D'$ and therefore $\alpha'(D') = \top$, giving $\alpha'(D) = \top$. Thus $\alpha' \models F \cup \{\ell \vee C\}$.

## Depends on

- [RUP and RAT clauses](../../../propositional-logic/proof-certificates/rup-and-rat-clauses.md)
- [Soundness of Reverse Unit Propagation (RUP) clause addition](rup-soundness-via-unit-propagation.md)

## Proof depends on

- [Soundness of Reverse Unit Propagation (RUP) clause addition](rup-soundness-via-unit-propagation.md)
- [Adding a RAT clause preserves satisfiability](../../../propositional-logic/sat-solving/adding-a-rat-clause-preserves-satisfiability.md)

## Sources

- M. Järvisalo, M. J. H. Heule, and A. Biere, "Inprocessing rules", in *IJCAR 2012*, LNCS 7364, Springer, 2012, pp. 355–370, [doi:10.1007/978-3-642-31365-3_28](https://doi.org/10.1007/978-3-642-31365-3_28) (Proposition 1: explicit literal-flip proof that RAT clause addition preserves satisfiability).
- B. Kiesl, A. Rebola-Pardo, M. J. H. Heule, and A. Biere, "Simulating strong practical proof systems with extended resolution", *Journal of Automated Reasoning* 64:1247–1267, 2020, [doi:10.1007/s10817-019-09536-w](https://doi.org/10.1007/s10817-019-09536-w) (Section 3.2: RAT satisfiability preservation via pivot flip).
