# One-iteration unfolding of a while loop

With a `false` guard the state
is unchanged; with a `true` guard the body runs first and then the loop
continuation unfolds; any other guard value gives `error`.
