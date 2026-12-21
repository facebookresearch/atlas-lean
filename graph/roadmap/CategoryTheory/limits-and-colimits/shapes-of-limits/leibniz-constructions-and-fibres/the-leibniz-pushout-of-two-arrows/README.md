# The Leibniz pushout of two arrows

Given a bifunctor F and arrows a:X → Y and b:U → V in its two input categories, a pushout corner consists of an object P with maps from F(Y,U) and F(X,V) exhibiting P as their pushout over F(X,U). It also has a map P → F(Y,V) whose composites with the two canonical pushout maps are respectively F(Y,b) and F(a,V).

## Idea

A bifunctor applied to two arrows gives a square. The pushout of its two outgoing edges gathers the two adjacent corners and maps canonically to the fourth corner.

## Statements

- [Data for the pushout corner of a bifunctor](data-for-the-pushout-corner-of-a-bifunctor.md) — `CategoryTheory.Functor.PushoutObjObj`.
