# Page-sequence-number-guarded redo is idempotent

Fix a set $C$ of possible contents of one page and a redo record with positive integer log sequence number $s$ and partial redo map $f:C\rightharpoonup C$. Use the usual integer order for sequence numbers. A page image is a pair $I=(c,p)$ with $c\in C$ and $p$ a nonnegative integer. The page sequence number $p$ records the last logged change reflected in the image, with $0$ reserved for an image with no logged change. Define the partial map $R_s$ by $R_s(c,p)=(c,p)$ if $p\ge s$, and $R_s(c,p)=(f(c),s)$ if $p<s$ and $c$ is in the domain of $f$. In the remaining case $R_s$ is undefined. For every image $I$ in the domain of $R_s$, the image $R_s(I)$ is also in its domain and $R_s(R_s(I))=R_s(I)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth, and S. Sudarshan, Database System Concepts, 7th ed., Chapter 19 companion slides, slides 19.61–19.62 and 19.71. https://www.db-book.com/slides-dir/PDF-dir/ch19.pdf
