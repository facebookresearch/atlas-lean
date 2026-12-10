# Paraconsistent logic

This page says what it means for a logic, given abstractly by a consequence relation, to tolerate contradictions, that is, when a contradictory theory may still fail to derive every formula. It also compares two ways of stating this property.

**Setting.** A logic is a pair $\mathbf{L}=\langle\mathrm{For},\Vdash\rangle$ of a set of formulas, containing a unary connective $\neg$, and a consequence relation between sets of formulas and formulas. Here $\Gamma$ ranges over sets of formulas (theories) and $A,B$ over formulas. $\Gamma,A$ stands for $\Gamma\cup\{A\}$, and $\Gamma\not\Vdash B$ means that $\Gamma\Vdash B$ fails. The relation $\Vdash$ is *reflexive* if $\Gamma\Vdash A$ whenever $A\in\Gamma$. It is *transitive* if $\Delta\Vdash A$ whenever $\Gamma\Vdash A$ and $\Delta\Vdash C$ for every $C\in\Gamma$. A theory $\Gamma$ is *explosive* if $\Gamma,A,\neg A\Vdash B$ for all $A,B$, and a logic is explosive when all of its theories are. The *principle of explosion* (PPS) says that $\mathbf{L}$ is explosive.

**Definition.** $\mathbf{L}$ is *paraconsistent* if (PL1) there are $\Gamma,A,B$ with $\Gamma\Vdash A$, $\Gamma\Vdash\neg A$ and $\Gamma\not\Vdash B$; equivalently, when $\Vdash$ is reflexive and transitive, (PL2) there are $\Gamma,A,B$ with $\Gamma,A,\neg A\not\Vdash B$, that is, PPS fails.

Paraconsistency is defined as a property of a consequence relation, whatever its presentation. Paraconsistency is thus the failure of explosion, not the failure of non-contradiction: most paraconsistent logics in the literature are themselves non-contradictory. Here a theory $\Gamma$ is *contradictory* if $\Gamma\Vdash A$ and $\Gamma\Vdash\neg A$ for some $A$. A logic is contradictory when all of its theories are, and the *principle of non-contradiction* (PNC) says that $\mathbf{L}$ is non-contradictory.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2.2 (definitions PL1 and PL2; Fact 2.7).
