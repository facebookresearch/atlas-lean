# Mennicke–Newman common first coordinate

For a Dedekind domain $A$, a nonzero ideal $\mathfrak q$ and a nonempty finite family $(a_i,b_i)\in W_{\mathfrak q}(A)$, there are pairs $(a,c_i)\in W_{\mathfrak q}(A)$ with a common first coordinate and $(a_i,b_i)\sim_{\mathfrak q}(a,c_i)$ for every $i$.

## Proof sketch

Choose $0\ne d\in\mathfrak q$ and replace each pair by a representative $(a_i,b_i'd)$ modulo $dA$. If $b_i'=0$, then $a_i$ is a unit; replace $b_i'$ by $a_i$ using a permitted second-coordinate change with coefficient $d$. Inductively suppose the first $n-1$ pairs have common first coordinate $a$ and second coordinates $c_i d$, with $c_i\ne0$. Adjust the last coefficient in its residue class modulo $a_nA$ so that $c_n$ is coprime to $J=d(\prod_{i<n}c_i)A$, using the coprime-residue adjustment theorem. If the adjusted coefficient is zero, then $J=A$ and $a_n$ is a unit, so replace it by $a_n$. Since $a-a_n=vd$, write $v=rc_n-s\prod_{i<n}c_i$. Then $a+s(\prod_{i<n}c_i)d=a_n+rc_nd$ is a common first coordinate obtained by permitted first-coordinate changes. The change from $b_n'd$ to $c_nd$ uses a coefficient in $dA$. Hence all the equivalences hold modulo $dA$ and therefore modulo $\mathfrak q$; unimodularity is preserved.

## Depends on

- [Relative unimodular pairs](relative-unimodular-pairs.md)
- [Relative elementary equivalence of unimodular pairs](relative-elementary-pair-equivalence.md)

## Proof depends on

- [A relative pair has a representative modulo a smaller principal ideal](principal-stricter-ideal-pair-representative.md)
- [A unimodular pair admits a coprime residue adjustment](dedekind-coprime-residue-adjustment.md)
- [Elementary pair moves preserve relative unimodularity](elementary-pair-moves-preserve-unimodularity.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma 2.4, full induction and coefficient adjustment, printed p.66.
