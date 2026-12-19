# Autoregressive extension of a next-token map

Let $\Sigma$ be a finite nonempty alphabet and let $f:\Sigma^*\to\Sigma$
assign a token to each finite word, including the empty word. Write $u a$
for the word obtained by appending the single symbol $a$ to $u$. The
extension $R_f(k,x)$ of a word $x$ by $k$ tokens is defined for every
integer $k\ge 0$ by

$$
R_f(0,x)=x,\qquad R_f(k+1,x)=R_f(k,x)\,f(R_f(k,x)).
$$

For a step count $t:\mathbb N\to\mathbb N$ and $n=|x|$, the extended
word is $R_f(t(n),x)$.

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §2, p. 4, recursion before §2.1.
