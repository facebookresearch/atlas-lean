# Scalar recycle, purge and bypass loop

The following steady-flow balances use one common flow basis, for example mol/s for every species. The recycle, purge and bypass fractions are dimensionless. The balance and split equations are model assumptions; the conclusions below follow algebraically from them.

**Partial recycle.** Let $f_0\ge 0$ be the fresh feed of a conserved quantity, $f\in\mathbb R$ its loop flow and $0\le r<1$ the fraction returned. Then

$$
f=f_0+rf\quad\Longleftrightarrow\quad f=\frac{f_0}{1-r}.
$$

**Full recycle.** At $r=1$, for any real $f_0$ and $f$, the balance $f=f_0+f$ holds if and only if $f_0=0$. Thus zero fresh feed leaves the loop flow undetermined, while any nonzero fresh feed is incompatible with this balance.

**Purge.** Let $a\ge 0$ be the fresh flow of an inert species and $0<p\le 1$ the fraction purged. Let $f,P,R$ be its flow before the split, in the purge and in the return, respectively. If the purge is the species’ only exit at steady flow, $a-P=0$. For the nonselective split $P=pf$, $R=(1-p)f$, these hypotheses give

$$
f=a/p,\qquad P=a,\qquad R=(1-p)a/p.
$$

**Bypass and mixing.** For a finite species set $S$, let $F,U:S\to\mathbb R_{\ge0}$ be the feed and unit-outlet flow vectors. A bypass fraction $0\le b\le1$ supplies one mixer inlet $q_1=bF$; the other is $q_2=U$. The unit outlet is an independent input to this balance. Set $T(q)=\sum_{s\in S}q(s)$ and $M=q_1+q_2$. Then $T(M)=T(q_1)+T(q_2)$. If $T(M)>0$, let $J=\{j\in\{1,2\}:T(q_j)>0\}$ and $w_j=T(q_j)/T(M)$ for $j\in J$. The $w_j$ are nonnegative, sum to one, and for every species $s$ the outlet fraction is

$$
\frac{M(s)}{T(M)}=\sum_{j\in J}w_j\,\frac{q_j(s)}{T(q_j)}.
$$

## Remarks

In “Common Units,” the BCcampus textbook *Foundations of Chemical and Biological Engineering I* says that a mixer combines its input streams into a single outlet stream and that a splitter yields several streams of identical composition. For a recycle loop, *Introduction to Chemical Engineering Processes* (Wikibooks, 10 November 2017) asks for one mass balance at the point where the streams recombine and another at the split, and notes that the splitting ratio is often known.

Those passages describe the model assumptions. Neither states the recycle and purge closed forms, the full-recycle boundary, or the composition formula over positive-flow inlets. For recycle, collecting terms gives $(1-r)f=f_0$; for purge, substituting $P=a$ into $P=pf$ gives the loop flow and hence the return. For bypass, divide the componentwise sum by its positive total, omitting zero-total inlets before forming inlet compositions. The [formalization of the four clauses](https://github.com/facebookresearch/atlas-lean/blob/4fc6dfe52cdd3362b8df114c6b10dfcaf3a8e528/Domains/Chemistry/ProcessBalances/ScalarRecyclePurgeBypass.lean#L73-L122) records these deductions; it is not an independent source for the physical assumptions.

The solution for partial recycle divides by $1-r$, so it cannot be used at full recycle. When $r=1$ and $f_0=0$, every real $f$ solves the equation; only nonnegative values represent flow in the specified direction. In the purge balance, $p=1$ gives zero return, while $p=0$ is outside the theorem.

The bypass uses the [ideal mixer and nonselective splitter](ideal-mixer-and-nonselective-splitter.md). It does not assume that the total unit outlet equals the total sent to the unit. The mixture weights are the shares of the *mixed outlet*, not the feed split $b$ and $1-b$ in general. A zero-total inlet has no defined composition and is omitted. If both totals are zero, the outlet flow is zero and the theorem assigns it no composition. Flow fractions are dimensionless: they are mole fractions on a molar-flow basis and mass fractions on a mass-flow basis.

## Sources

- *Foundations of Chemical and Biological Engineering I*, BCcampus Pressbooks edition, [“Unit Operations and Material Balances,” subsection “Common Units”](https://pressbooks.bccampus.ca/chbe220/chapter/unit-operations-and-material-balances/): an ideal mixer combines its feeds and a nonselective splitter preserves composition across its flowing outlets.
- *Introduction to Chemical Engineering Processes*, [“How to Analyze a Recycle System,” revision of 10 November 2017](https://en.wikibooks.org/w/index.php?title=Introduction_to_Chemical_Engineering_Processes/How_to_Analyze_a_Recycle_System&oldid=3325796), “Differences between Recycle and non-Recycle systems,” including “Assumptions at the Splitting Point” and “Assumptions at the Recombination Point.”
