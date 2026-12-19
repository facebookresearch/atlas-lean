# Message positions in the iterated array

At offset zero use the four base positions. At successor offset, prepend the message index of
the new constituent of rank $i=t+4$ to the previous tuple of indices. Its dimension uses
ordinary natural subtraction, exact because $i\ge4$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13, p. 131 (iterated message shape).
