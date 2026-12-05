# Full-support probability distribution on `k`-faces

A function `prob : Finset ℕ → ℝ`
is a weighting of the `k`-vertex faces of `K` when it vanishes outside `facesOfCard K k`, is
strictly positive on `facesOfCard K k` (full support), and sums to `1` over `facesOfCard K k`.
For `k = d + 1` this is a weighting of a pure `d`-dimensional complex; for `k ≤ d + 1` it is
a face distribution. The sum condition forces `facesOfCard K k` to be nonempty.
