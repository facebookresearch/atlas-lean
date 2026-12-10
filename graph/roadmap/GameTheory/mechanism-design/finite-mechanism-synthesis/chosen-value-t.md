# Chosen Value T

Row `θ`: copy the objective row serially, scan it by index (every access to an entry is a
serial read of the copied row), and read out the chosen value.
