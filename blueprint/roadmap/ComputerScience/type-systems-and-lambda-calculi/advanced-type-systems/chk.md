# The membership check on raw terms

`chk n m ok t`: the term `t` has the shape `m` at width
`n`. A bound variable `bvar j` of `t` may occur, in negative position only, exactly when
`ok.getD j false`. A block's own variables are allowed in its body. The bound with index `i` of a
positive block sees the block's first `i` variables as forbidden: Pierce's stipulation.
