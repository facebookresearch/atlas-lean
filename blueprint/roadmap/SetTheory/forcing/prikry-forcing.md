# Prikry forcing singularizes a measurable cardinal

Let $M$ be a countable transitive model of ZFC, and let $\kappa$ be a measurable cardinal in $M$
with a normal measure $U \in M$ on $\kappa$: a nonprincipal, $\kappa$-complete, normal ultrafilter on
$\kappa$, which is closed under diagonal intersections. The *Prikry forcing* $P \in M$ for $U$ consists of the pairs
$(s, A)$ with $s$ a finite increasing sequence of ordinals below $\kappa$ (the stem; the source writes
"finite sequence" and works with increasing stems) and $A \in U$,
where $(s_1, A_1) \le (s_0, A_0)$ iff $s_0$ is an initial segment of $s_1$, every element of
$s_1 \setminus s_0$ lies in $A_0$, and $A_1 \subseteq A_0$. Let $G$ be $M$-generic on $P$ and let
$s^*$ be the union of the stems of the conditions in $G$. Then:

1. $s^*$ is an $\omega$-sequence cofinal in $\kappa$, so $M[G] \models \mathrm{cf}(\kappa) = \omega$;
2. $P$ adds no new bounded subsets of $\kappa$: every $a \in M[G]$ with $a \subseteq \lambda$ for
   some $\lambda < \kappa$ belongs to $M$;
3. $M$ and $M[G]$ have the same cardinals.

So $\kappa$, regular in $M$, is a singular cardinal of cofinality $\omega$ in $M[G]$ while every
cardinal is preserved; this uses a measurable cardinal in the ground model, not merely ZFC.

## Depends on

- [Measurable cardinal](../large-cardinals/measurable-cardinal.md)
- [Normal ultrafilter](../large-cardinals/measures-and-ultrapowers/normal-ultrafilter.md)
- [The generic model theorem](generic-extensions/generic-model-theorem.md)

## Proof depends on

- [The forcing theorem](generic-extensions/forcing-theorem.md)

Also needed: homogeneity for colourings of finite subsets of a measure-one set into fewer than $\kappa$ colours (Sinapova, Lemma 1, stated there without proof; [Rowbottom's theorem](../large-cardinals/measures-and-ultrapowers/rowbottom-theorem.md) is the two-colour case), and the $\kappa^+$-chain condition with the preservation of cardinals $\ge \kappa^+$ (Sinapova, Lemma 3 and Corollary 4); an argument for ccc forcing alone does not suffice.

## Expansion

A sound expansion uses that every measurable cardinal carries a normal measure
([measurable iff normal ultrafilter](../large-cardinals/measures-and-ultrapowers/measurable-iff-normal-ultrafilter.md)),
that normal measures are closed under diagonal intersections
([normal ultrafilters extend the club filter](../large-cardinals/measures-and-ultrapowers/normal-ultrafilters-extend-the-club-filter.md)),
and adds pages for: the homogeneity lemma for colourings $F\colon A^{<\omega} \to \tau$ with
$\tau < \kappa$ and $A \in U$ (Sinapova, Lemma 1), which extends
[Rowbottom's theorem](../large-cardinals/measures-and-ultrapowers/rowbottom-theorem.md) from two
colours to fewer than $\kappa$ colours; the
$\kappa^+$-chain condition of $P$ and the preservation of cardinals at least $\kappa^+$ (Lemma 3 and
Corollary 4); the Prikry property, that every condition $(s, A)$ has a direct extension $(s, B)$
deciding a given statement of the forcing language (Lemma 5); and the deductions of items 1–3
(Lemma 2, Lemma 6 and Corollaries 7–8). The source states these over the universe $V$; the
expansion reads them over a countable transitive ground model as above.

## Sources

- Dima Sinapova, *Math 512, Fall 14: Combinatorial Set Theory, Week 9*, lecture notes, University of
  Illinois at Chicago, 2014, Section 1 (the Prikry poset; Lemmas 1–3, Corollary 4, Lemma 5 (the
  Prikry property), Lemma 6 and Corollaries 7–8),
  <http://homepages.math.uic.edu/~sinapova/Math%20512,%20Fall%2014%20Notes%20Week%209.pdf>.
