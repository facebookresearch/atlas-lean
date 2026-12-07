# Ready Read

Run `before` from the empty register, check readiness, allow `between` to interleave, then
perform one atomic read if readiness was positive. Both histories contain publications and reads
by other readers; their lengths and values are unrestricted.
