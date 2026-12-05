# One level of Strassen's recursion

Let $S$ be a ring and $m \in \mathbb{N}$, and let $a$
and $b$ be $2 \times 2$ matrices whose entries are $m \times m$ matrices over $S$. Run Strassen's
straight-line program over the ring of $m \times m$ matrices on the entries of $a$ and $b$: the
four returned blocks assemble to the product of the $2m \times 2m$ matrices with blocks $a_{ik}$
and $b_{kj}$. The run uses seven products and eighteen sums or differences of $m \times m$
blocks.
