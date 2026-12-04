# Starts

Starting at `d`, accumulate each supplied phrase's length minus the overlap `w`, including
the terminal cut. For arbitrary word lists subtraction saturates; actual parse phrases are
strictly longer than `w` and this gives increasing starts.
