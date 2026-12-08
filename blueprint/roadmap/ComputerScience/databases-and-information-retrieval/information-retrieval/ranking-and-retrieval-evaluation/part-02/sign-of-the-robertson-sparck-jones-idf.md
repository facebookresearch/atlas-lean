# Robertson–Spärck Jones weight of a term in every document

For a collection of $N \ge 1$ documents, the Robertson–Spärck Jones weight $\mathrm{idf}_{\mathrm{RSJ}} = \log \frac{N - \mathrm{df} + 1/2}{\mathrm{df} + 1/2}$
of a term that occurs in every document, $\mathrm{df} = N$, is $-\log(2N + 1) < 0$.

## Remarks

Over $0 \le \mathrm{df} \le N$, the weight is negative exactly when $\mathrm{df} > N/2$ ([Negative RSJ boundary](rsj-neg-iff.md)) and zero exactly when
$\mathrm{df} = N/2$ ([Zero RSJ boundary](rsj-eq-zero-iff.md)). The classical weight $\log(N/\mathrm{df})$ is $0$ for a term in every document
([Idf eq zero of forall mem](../../information-retrieval/idf-eq-zero-of-forall-mem.md)) and positive for a term in some but not every document
([Idf pos](../../information-retrieval/idf-pos.md)).

## Proof

At $\mathrm{df} = N$ the ratio $\frac{N - \mathrm{df} + 1/2}{\mathrm{df} + 1/2}$ is $\frac{1/2}{N + 1/2} = \frac{1}{2N+1}$, whose logarithm is $-\log(2N + 1)$, negative since $2N + 1 > 1$.

## Expansion

Statement prerequisites:

- [Rsj](rsj.md)

## Sources

- S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and beyond*, Foundations and Trends in Information Retrieval 3(4) (2009), Section 3.1, Equation (3.3), p. 349 (the Robertson/Spärck Jones weight without relevance information).
