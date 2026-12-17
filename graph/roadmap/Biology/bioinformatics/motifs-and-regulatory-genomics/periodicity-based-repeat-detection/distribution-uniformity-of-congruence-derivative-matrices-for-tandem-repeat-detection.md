# Distribution uniformity of congruence-derivative matrices for tandem repeat detection

**Definitions.** Let $s=s_1\cdots s_n$, with $n\ge1$, be a DNA sequence over $\{A,C,G,T\}$ and $u_\alpha(k)=1$ if $s_k=\alpha$, else $0$. For a candidate period $p\ge1$, the **congruence derivative (CD) matrix** is the $4\times p$ matrix of nucleotide counts at periodic positions,

$$f_{\alpha,j}=\sum_{k\le n,\ k\equiv j\ (\mathrm{mod}\ p)}u_\alpha(k),\qquad \alpha\in\{A,C,G,T\},\ j=1,\dots,p .$$

Its $4p$ entries sum to $n$, with mean $n/(4p)$. Define

$$DU(p)=\sum_{\alpha}\sum_{j=1}^p\Big(f_{\alpha,j}-\frac n{4p}\Big)^2,\qquad NDU(p)=\frac{DU(p)}n,\qquad CP(p)=\frac np,\qquad PR(p)=\frac1n\sum_{j=1}^p\max_\alpha f_{\alpha,j},$$

the distribution uniformity, its normalized form, the copy number and the perfect level. The column-wise most frequent nucleotides $d_j=\arg\max_\alpha f_{\alpha,j}$ spell the **consensus repeat unit** of length $p$, and the off-maximum entries of each column count mismatches against that consensus.

**Properties.** $DU(p)$ is small when nucleotides are spread evenly over the periodic positions (no period-$p$ structure) and large when each column is dominated by one nucleotide. If $p$ divides $n$, every column sums to $n/p$, and

$$NDU(p)\le\frac34\,\frac np=\frac34\,CP(p),$$

with equality when $s$ is a perfect tandem repeat of a unit of length $p$, each column then containing three zeros and one entry $n/p$. For approximate repeats, $PR(p)$ is the fraction of positions matching the consensus. Repeats and genomic periodicities are identified as the periods at which $NDU$ stands out from its background over a scan of $p$, after which the CD matrix directly gives the consensus pattern, copy number and perfect level, which a Fourier power spectrum does not.

## Remarks

Yin takes a DNA sequence of length $n$ and a periodicity $p$, and leaves $n \ge 1$ and $p \ge 1$ implicit; $NDU(p)$ and $PR(p)$ divide by $n$, and the CD matrix has $p$ columns. Yin states that the distribution uniformity of every DNA sequence lies in $[0, 3n^2/(4p)]$ (Section 2.2, after Eq. (4)); this fails when $p$ does not divide $n$, see the Expansion. For tandem perfect repeats, the CD matrix has, in each column, three zero entries and one nonzero entry, equal to $n/p$, and $NDU(p) = \tfrac34\, CP(p)$ (Eqs. (4) and (8)).

See also [Distribution uniformity of congruence-derivative matrices for tandem repeat detection](distribution-uniformity.md), which defines the CD matrix, $DU(p)$, $NDU(p)$, $CP(p)$, $PR(p)$ and consensus repeat units, with positions and columns numbered from $0$, and [Properties of the distribution uniformity of congruence-derivative matrices](distribution-uniformity-spec.md), which states that $DU(p)$ is $4p$ times the variance of the entries of the CD matrix, that a consensus repeat unit exists and how the entries count mismatches against it, and that, when $p$ divides $n$ and $n\ge1$, $NDU(p)\le\frac34\,CP(p)$, with equality exactly when $s$ is a perfect tandem repeat of a unit of length $p$, equivalently when $PR(p)=1$.

## Expansion

The following is derived here, not stated in the source. The bound follows because, for a column with fixed total $n/p$, the sum of squared deviations from the constant $n/(4p)$ is maximized by putting all mass on one entry, which contributes $(3n/(4p))^2+3(n/(4p))^2=3n^2/(4p^2)$ per column, hence $3n^2/(4p)$ for $DU$. The CD matrix is a sufficient statistic for the discrete Fourier power at frequencies that are multiples of $n/p$, so the uniformity measure generalizes earlier period-3 coding signals to arbitrary periods while keeping positional information. Multiples of a true period $p$ also give large values.

$DU(p)$ is $4p$ times the variance of the $4p$ entries of the CD matrix. The range needs $p \mid n$: for $s = AAA$ and $p = 2$, $f_{A,1} = 2$, $f_{A,2} = 1$ and the other entries are $0$, so $DU(2) = 31/8 > 27/8 = 3n^2/(4p)$. When $p$ divides $n$, equality $NDU(p) = \tfrac34\, CP(p)$ holds only if every column has at most one nonzero entry, that is, only for a perfect tandem repeat of a unit of length $p$, and exactly when $PR(p) = 1$.

## Sources

- Changchuan Yin, "Identification of repeats in DNA sequences using nucleotide distribution uniformity", *Journal of Theoretical Biology* 412 (2017), 138–145, <https://doi.org/10.1016/j.jtbi.2016.10.013>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1608.00567v1.
- Changchuan Yin, "Identification of repeats in DNA sequences using nucleotide distribution uniformity", arXiv:1608.00567v1 (2016), Section 2 (Definitions 2.1–2.6, Eqs. (1)–(10), Fig. 1, Algorithm 1), <https://doi.org/10.48550/arXiv.1608.00567>.
