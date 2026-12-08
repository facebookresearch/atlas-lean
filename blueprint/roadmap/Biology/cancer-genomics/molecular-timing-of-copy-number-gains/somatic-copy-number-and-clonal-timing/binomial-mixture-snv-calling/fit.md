# The fitting sequence

Step `0` takes the prior means and the hard assignment under them.
Each later step, while running, reassigns genotypes, updates the parameters, and keeps running
exactly when the complete-data log posterior increased.
