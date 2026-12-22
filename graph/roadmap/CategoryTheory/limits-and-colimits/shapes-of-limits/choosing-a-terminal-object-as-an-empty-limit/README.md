# Choosing a terminal object as an empty limit

In a category $C$ with a terminal object (one admitting exactly one arrow from every object), Mathlib chooses the vertex of the limit of the empty diagram as its terminal object. The empty indexing category here uses Lean’s lowest universe.

## Idea

This construction selects a particular vertex. Saying that a given object is terminal instead specifies a universal property of that object.

## Statements

- [Choosing a terminal object as an empty limit](statement.md) — `CategoryTheory.Limits.terminal`.
