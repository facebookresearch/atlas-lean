# Acomplete iff

The book's Chapter 4 definition of almost-completeness: `acomplete t`
is `h t ≤ mh t + 1`. Our `acomplete` is the recursive (height, min-height)
characterisation at every node, which is equivalent (the bound is inherited
by children, and siblings' heights differ by at most one).
