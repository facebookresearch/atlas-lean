# Functors preserving zero morphisms

Let $C,D$ be categories with zero morphisms: each pair $X,Y$ has a distinguished arrow $0_{X,Y}$ that stays zero under composition on either side. A functor $F:C\to D$ preserves zero morphisms if $F(0_{X,Y})=0_{F(X),F(Y)}$ for every pair of objects $X,Y$ of $C$.

## Idea

A zero arrow is distinguished in each hom set. Preserving it makes an equation asserting that a composite vanishes meaningful after mapping the diagram.

## Statements

- [The zero morphism condition](the-zero-morphism-condition.md) — `CategoryTheory.Functor.PreservesZeroMorphisms`.
