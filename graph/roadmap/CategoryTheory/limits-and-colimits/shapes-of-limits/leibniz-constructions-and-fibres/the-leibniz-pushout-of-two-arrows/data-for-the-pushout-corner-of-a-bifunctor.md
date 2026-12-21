# Data for the pushout corner of a bifunctor

Given a bifunctor F and arrows a:X → Y and b:U → V in its two input categories, a pushout corner consists of an object P with maps from F(Y,U) and F(X,V) exhibiting P as their pushout over F(X,U). It also has a map P → F(Y,V) whose composites with the two canonical pushout maps are respectively F(Y,b) and F(a,V).

Source: Mathlib, [`CategoryTheory.Functor.PushoutObjObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackObjObj.lean#L73 "CategoryTheory.Functor.PushoutObjObj").
