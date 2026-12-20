# Polynomial sampler with a bit-string seed

For $n$ distinct labels in a finite field $K$, identify all $t$ polynomial coefficients with a
bit-string seed by a bijection. Evaluate the degree-below-$t$ polynomial at each label and mark
its value when it belongs to $E\subseteq K$. A uniform seed gives uniform coefficients jointly.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.14(4), pp. 106–107; The exercise asks to improve the seed budget for dyadic biases. Here a uniform bit seed specifies t field coefficients, and membership in a chosen subset after evaluation at distinct labels defines each output bit.
