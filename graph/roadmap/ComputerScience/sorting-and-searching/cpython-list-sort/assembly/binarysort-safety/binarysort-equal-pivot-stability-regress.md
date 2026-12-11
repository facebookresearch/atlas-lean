# Binarysort equal pivot stability regression

With tagged equal keys, strict comparison is false and the search takes
the right branch past both older equal entries.  The full sort then shifts a
larger key and inserts the saved equal pivot after the older payloads.
