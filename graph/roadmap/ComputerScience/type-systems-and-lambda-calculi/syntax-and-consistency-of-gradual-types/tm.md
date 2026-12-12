# Gradual λ-terms

In scope size $n$, a term is a constant, a de Bruijn variable with
index less than $n$, an abstraction with a gradual annotation and body in scope size $n+1$,
or an application of two terms in scope size $n$ carrying a natural-number source label.
Index zero denotes the most recently bound variable. An omitted annotation stands for `?`.
Raw syntax admits repeated labels; the typing judgment excludes them.
