# Experiment

A finite VQE experiment. The accumulator stores the observed parameter/energy history and
its path probability. The classical optimizer reads the entire preceding history; a fresh
independent batch is measured after each update.
