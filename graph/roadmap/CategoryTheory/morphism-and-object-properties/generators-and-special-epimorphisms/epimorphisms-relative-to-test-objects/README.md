# Epimorphisms relative to test objects

Let $P$ be an object property in a category $C$. An arrow $f:X\to Y$ is a local epimorphism relative to $P$ if, for every object $Z$ satisfying $P$, precomposition with $f$ is injective from the arrows $Y\to Z$ to the arrows $X\to Z$.

## Idea

Ordinary epimorphisms can be tested against all targets. Here two candidate arrows are compared only when their common target belongs to the prescribed class.

## Statements

- [Cancellation into a class of targets](definition.md) (`CategoryTheory.ObjectProperty.localEpi`)
