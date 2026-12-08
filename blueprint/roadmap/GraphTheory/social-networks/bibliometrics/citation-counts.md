# From reference rows to citation counts

A work-level citation count answers a specific question: how many distinct eligible works were observed citing this target? It counts incoming links, not appearances of a reference string, database records or distinct authors.

Fix a finite target corpus $P$ of resolved works and a finite set $S$ of eligible citing works. For each admitted reference row, resolve both ends to work keys, keep it only if its source is in $S$ and its target is in $P$, and discard links from a work to itself. Distinct works by the same creator remain eligible. Take the **set** $E$ of the remaining ordered pairs, from citing to cited. Each pair has unit weight, irrespective of how many rows supported it.

**Definition.** The observed count for each target $p$ in $P$ is

$$
c_E(p)=\left|\{s\in S:(s,p)\in E\}\right|.
$$

Specify the database coverage, document types, snapshot and citing-publication window when reporting these sets. A work outside $P$ can be a source. A work in $P$ with no incident incoming pair gets a zero, not a missing row. Zero means no eligible citing work was observed under this policy. It does not mean no citation exists anywhere.

## A database exercise

An invented citing work U contains two mentions of A. One index records `U → print-17`; another records `U → scan-42`. Under the [catalog crosswalk](records-and-works.md) both observations map to `(U,A)`. They give A one citing work even if more mention or provenance rows arrive. Counting rows before and after deduplication answers different questions.

Use [set projection](../../../ComputerScience/databases-and-information-retrieval/relational-model-and-query-languages/relational-algebra/project.md) on the resolved rows to keep only source and target keys. Start the count from the target list, not just the resulting pairs, or uncited works will disappear. Compare [document frequency](../../../ComputerScience/databases-and-information-retrieval/information-retrieval/information-retrieval/df.md): it counts *documents containing a term*, not the number of times the term occurs. Here the distinct objects are *works citing a target*, not search results.

## Depends on

None beyond finite sets and cardinality.

## Proof depends on

None.

## Sources

- [*The OpenCitations Index: description of a database providing open citation data*](https://doi.org/10.1007/s11192-024-05160-7), “Representing citation data,” Fig. 1 and the citing/cited entity descriptions (direction and deduplication); “Provenance, change tracking, and dataset metadata” (provenance). The finite sets, window and loop exclusion specify the exercise's counting policy, not a coverage guarantee of that database.
