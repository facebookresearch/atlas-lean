# Top-k queue for document scores

Fix an integer $k \ge 1$. The input is a finite stream of pairs $(d,s)$ in
strictly increasing order of document identifier $d$, with nonnegative real
scores $s$. Identifiers belong to a linearly ordered set. Rank a pair first
by higher score, then by smaller identifier.

Start with an empty list of capacity $k$, kept in rank order. Before each
pair arrives, set the threshold $\theta$ to zero if the list has fewer than
$k$ entries and to the last entry's score otherwise. For $s \le \theta$ leave
the list unchanged. For $s > \theta$, remove the last entry if the list is
full, then insert $(d,s)$ in rank order. The output is the final list.

## Sources

- N. Tonellotto, C. Macdonald and I. Ounis, [*Efficient Query Processing for Scalable Web Search*](https://eprints.gla.ac.uk/174036/7/174036.pdf), Foundations and Trends in Information Retrieval, 2018, §3.1, manuscript pp. 35 and 36 (threshold, queue operations and equality at a later identifier).
- Apache Lucene 9.12.2, [*TopScoreDocCollector*](https://lucene.apache.org/core/9_12_2/core/org/apache/lucene/search/TopScoreDocCollector.html), class description (ranking convention only).
