# Encode Instance

Binary encoding of a knapsack instance: capacity first, then the explicit list of weight/value
pairs. The product codec delimits its first component and the list codec delimits each entry.
