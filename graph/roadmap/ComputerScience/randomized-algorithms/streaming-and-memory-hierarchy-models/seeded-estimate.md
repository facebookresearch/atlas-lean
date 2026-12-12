# Seeded Estimate

Query the existing Count-Min table with one seed per row, from a fixed tuple of seeds that
may repeat a seed. Outside the queried row range the extension uses row zero; the deterministic
estimator never visits those indices.
