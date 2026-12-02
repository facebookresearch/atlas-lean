# Valuation aggregation in Post's many-valued logic

Let $N = \{1, \dots, n\}$, $n \ge 1$, be a set of individuals and $F_0$ a set of atomic propositions; the propositions $F$ are generated from $F_0$ by a negation $\neg$ and a conjunction $\wedge$. Fix $t \ge 2$ and the truth values $T = \{0, 1, \dots, t - 1\}$. A *valuation* is a map $v : F_0 \to T$, extended to $F$ by $v(\neg \varphi) = v(\varphi) + 1 \pmod t$ and $v(\varphi \wedge \psi) = \min(v(\varphi), v(\psi))$; $V$ is the set of valuations. A *literal* is $\neg^k p$ with $k \ge 0$ and $p \in F_0$; two literals are *different* if they involve different atoms. An *agenda* is a nonempty $Y \subseteq F$; $Y_0 = Y \cap F_0$. $Y$ is *atomically closed* if (1) every atom occurring in a proposition of $Y$ is in $Y$, (2) $\neg^k p \in Y$ for every $p \in Y_0$ and every $k < t$, and (3) $l \wedge l' \in Y$ for any two literals $l, l' \in Y$.

An *aggregation function* is a map $A : V^N \to V$. It is

- *independent of irrelevant alternatives* (IIA) if $A(v_1, \dots, v_n)(\varphi) = A(v'_1, \dots, v'_n)(\varphi)$ whenever $\varphi \in Y$ and $v_i(\varphi) = v'_i(\varphi)$ for all $i$;
- *responsive* if there are two different literals $\varphi_1, \varphi_2 \in Y$ such that for each $j \in \{1, 2\}$ some profile gives $A(\dots)(\varphi_j) = 0$ and some profile gives $A(\dots)(\varphi_j) \ne 0$;
- *anonymous* if $A(v_1, \dots, v_n)(\varphi) = A(v_{\sigma(1)}, \dots, v_{\sigma(n)})(\varphi)$ for every permutation $\sigma$ of $N$, every profile and every $\varphi \in Y$;
- *systematic* if there is one map $D : T^N \to T$ (a *decision method*) with $A(v_1, \dots, v_n)(\varphi) = D(v_1(\varphi), \dots, v_n(\varphi))$ for every profile and every $\varphi \in Y$;
- *weakly responsive* if $A(v_1, \dots, v_n)(\varphi) \ne A(v'_1, \dots, v'_n)(\varphi)$ for some profiles and some $\varphi \in Y$;
- a *dictatorship* if there is $i \in N$ with $A(v_1, \dots, v_n)(\varphi) = v_i(\varphi)$ for all profiles and all $\varphi \in Y$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- M. Pauly and M. van Hees, "Logical Constraints on Judgement Aggregation", *Journal of Philosophical Logic* 35(6) (2006), 569–585, <https://doi.org/10.1007/s10992-005-9011-x>; published version, in the University of Groningen repository: <https://pure.rug.nl/ws/files/9850537/journalphillogic.pdf>. Section 3 (valuations, literals, agendas, aggregation functions, anonymity, decision methods, systematicity) and Section 4 (IIA, dictatorship, responsiveness, atomic closure, weak responsiveness).
