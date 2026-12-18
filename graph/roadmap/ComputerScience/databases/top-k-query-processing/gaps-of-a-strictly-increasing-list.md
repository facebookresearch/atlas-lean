# Gaps of a strictly increasing list

Let $d_1 < d_2 < \dots < d_m$ be positive integers, with $m \ge 0$. Their gaps are $g_1 = d_1$ and $g_k = d_k - d_{k-1}$ for $2 \le k \le m$. Every gap
is a positive integer, and $d_k = g_1 + g_2 + \dots + g_k$ for $1 \le k \le m$, so the list of gaps determines the list $d_1, \dots, d_m$.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3 (a postings list is stored as the first docID followed by the gaps between successive docIDs, Table 5.3) and Section 5.3.2, exercises (a gap is never 0). <https://nlp.stanford.edu/IR-book/html/htmledition/postings-file-compression-1.html>, <https://nlp.stanford.edu/IR-book/html/htmledition/gamma-codes-1.html>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, "Compressing Inverted Lists", p. 22 (not read; unverified) (sorted document identifiers are stored as their first-order differences, the d-gaps). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
