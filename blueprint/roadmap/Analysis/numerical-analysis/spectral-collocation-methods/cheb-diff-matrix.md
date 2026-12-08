# Cheb Diff Matrix

Real restriction of the existing complex Chebyshev differentiation matrix: entrywise
real part of `MathlibExt.Analysis.Numerical.chebDifferentiation`. Column `j` is the real
part of the derivative of the interpolant of the `j`-th unit vector, evaluated at each
node in order from `cos 0` to `cos π`. At grid order zero the one node is `1` and the
matrix is zero.
