# The map from grid instances to finite path queries

For a grid tiling instance $I=(S,F)$ with a **finite** palette $S$, the map $R$ of Głuch, Marcinkowski and Ostropolski-Nalewaja returns a family of view languages $\mathcal Q$ and a target language $Q_0$. This is the finite-input scope of the construction; Definition 5.4 does not explicitly require $S$ to be finite. The alphabet $\Sigma$ consists of the letters $\alpha^t,x^t,y^t,d^t$ for $t\in\{C,W\}$, the letter $\omega$, and the grid letters

$$
(\ell,o,t,s)\in\{A,B\}\times\{H,V\}\times\{C,W\}\times S.
$$

Here $C,W$ mean cold and warm; $d$ denotes the paper's dollar-sign symbol. Write $\ell_o^t[s]$ for a grid letter. An omitted coordinate ranges over all its values, so $A_H^C$, for example, is a language of single letters, one for each shade. Write $U^t$ for all grid letters of temperature $t$, and $U_o^t[s]$ for those with orientation $o$ and shade $s$. Juxtaposition is concatenation and $+$ is union; an individual letter denotes its singleton language.

The family $\mathcal Q_{\rm good}$ consists of the following fifteen languages, in the order of §6:

1. $\omega$
2. $\alpha^C+\alpha^W$
3. $x^C+x^W$
4. $y^C+y^W$
5. $d^C+d^W$
6. $B_V^C+B_V^W$
7. $B_H^W+B_H^C$
8. $A_V^W+A_V^C$
9. $A_H^C+A_H^W$
10. $B_H^W A_V^W+B_V^C A_H^C$
11. $A_H^C B_V^C+A_V^W B_H^W$
12. $x^C U^C+x^C+x^W$
13. $U^C y^C+y^C+y^W$
14. $x^W+x^C+x^C A_H^C B_V^C$
15. $y^W+d^C+A_H^C B_V^C y^C+B_V^C y^C$

The family $\mathcal Q_{\rm bad}$ contains one language for each forbidden pair $((o,s),(o',s'))\in F$ and one for each shade $s\ne\mathrm{black}$ in $S$, respectively:

$$
\alpha^W x^W U_o^W[s] U_{o'}^W[s'] y^W \omega,
\qquad \alpha^W x^W B_V^W[s] d^W \omega.
$$

With $Z=\Sigma^{\le 4}$ the words of length at most four, $\mathcal Q_{\rm ugly}$ consists of the three languages

$$
\alpha^C Z U^W Z\omega,\qquad \alpha^W Z U^C Z\omega,\qquad
\alpha^C x^C B_V^C B_V^C y^C\omega.
$$

Finally, put $Q_{\rm start}=\alpha^C x^C A_H^C[\mathrm{gray}] B_V^C y^C\omega$. The distinction between a *family of views* and a *union of languages* matters here:

$$
\mathcal Q=\mathcal Q_{\rm good}\cup\mathcal Q_{\rm bad}\cup\mathcal Q_{\rm ugly},\qquad
Q_0=Q_{\rm start}\cup\bigcup_{L\in\mathcal Q_{\rm ugly}\cup\mathcal Q_{\rm bad}} L.
$$

## Depends on

- [Proper shadings of square grids](grid-shadings.md)
- [Regular path queries and finite path languages](path-queries.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §6, Notation 6.1 and the lists defining $R$, pp. 15:9–15:10.
