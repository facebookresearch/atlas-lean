# Log Abundance

Replace zeros by half the feature's least positive relative abundance, leave positive
values unchanged and take `log₂`. A feature never detected has no such minimum.
