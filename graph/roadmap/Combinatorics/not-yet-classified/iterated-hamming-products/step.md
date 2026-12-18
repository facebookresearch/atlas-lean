# Row-then-column response at one product step

Let $H$ be an outer binary constituent of length $n$ and dimension $k$. The message is a
$k$-by-$J$ array. Encode each column using $H$, transmit the resulting $n$ rows independently
through the inner end-to-end channel $P$, and decode each received column with $H$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise specifies recursive row decoding followed by Hamming column decoding. Here one step is modeled using a supplied outer constituent and an arbitrary independent inner row channel.
