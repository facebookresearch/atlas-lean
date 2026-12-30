# Lower bound on the density of forward schemes

Let $\Sigma$ be a finite alphabet of size $\sigma \ge 1$ and fix integers $k, w \ge 1$. A local scheme $f : \Sigma^{w+k-1} \to \{0,\dots,w-1\}$ selects the starting offset of a $k$-mer in each window. It is a **forward scheme** if, whenever $\omega'$ is obtained from a window $\omega$ by dropping its first letter and appending any $x \in \Sigma$,

$$f(\omega') \ge f(\omega) - 1.$$

Thus the selected position never moves backwards when the window slides by one base. In a string of $m+w+k-1$ i.i.d. uniform letters, let $W_i$ be the window starting at $i$ for $0 \le i \le m$. The density $d_{f,k,w}$ is the limit as $m \to \infty$ of the expected number of distinct positions $i+f(W_i)$ divided by $m+w$, the number of $k$-mer positions.

**Theorem.** If a forward scheme $f$ has density $d_{f,k,w}$, then

$$d_{f,k,w} \;\ge\; \frac{1.5 + \max\!\left(0, \left\lfloor \frac{k-w}{w} \right\rfloor\right) + \frac{1}{2w}}{w+k}.$$

## Remarks

The source's claims beyond the statement above.

Marçais, DeBlasio and Kingsford state that every [minimizer scheme](../minimizer-scheme.md) is forward (Section 2.1.2) (not read; unverified). Their [comparison of two i.i.d. random variables](../../../../../Probability/foundations/collisions-and-coupon-collection/collision-statistics-of-iid-samples/half-add-le-measure-real-le.md) is Lemma 2 (not read; unverified).

For fixed $k$, the authors note that the lower bound on the density factor $d_{f,k,w}(w+1)$ approaches $1.5$ as $w \to \infty$ (discussion of Theorem 3) (not read; unverified).

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Section 2.1.2, Lemma 2 and Theorem 3, <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
