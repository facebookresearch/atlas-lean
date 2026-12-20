# Huet’s encoding of binary words

For a word $w$ over $\{A,B\}$, its encoding $\widehat w$ is a λΠ-object of type $T\to T$ in the context $\Gamma_0$ of the Post construction. With $\varepsilon$ the empty word and $Aw,Bw$ denoting prefixing one letter, the defining terms are

$$
\begin{aligned}
\widehat\varepsilon &= \lambda y{:}T.\,y,\\
\widehat{Aw} &= \lambda y{:}T.\,a\,(\widehat w\,y),\\
\widehat{Bw} &= \lambda y{:}T.\,b\,(\widehat w\,y).
\end{aligned}
$$

The bound $y$ is fresh. Dowek writes $\widetilde w=|\widehat w|$ for the content of this encoding.

## Depends on

- [The λΠ-context for the Post construction](context-for-the-post-construction.md)
- [Content of a λΠ-object](content-of-an-object.md)

## Proof depends on

- [Typing in a pure type system](../../../calculus-of-constructions/typing-2.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §4, Definition 5 (attributed there to Huet).
